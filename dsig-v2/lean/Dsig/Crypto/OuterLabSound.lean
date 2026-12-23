import Dsig.Crypto.Phi71Field
import Dsig.Crypto.TailExtraction
import Dsig.Crypto.OuterWrap
import Dsig.Tactics.FieldAlg

/-!
# `Dsig.Crypto.OuterLabSound` — End-to-End Algebraic, Trace-JL, Geometry, and Norm Soundness of `OuterLab`

Mechanizes `crates/dsig-lattice-pcs/src/outer_lab.rs` over `Ring71 = Fp61[X] / Phi_71(X) = K m71`:

1. **Exact `build_next_lane` RLC Reduction (`buildNextLane_dot_sub_rhs_eq_rlc`, `buildNextLane_rlc_sound`)**:
   Formalizes `outer_lab.rs::build_next_lane` across all four commitment modes
   (`commit_t ∈ {false, true}` x `commit_h ∈ {false, true}`). Proves that
   `<lane_next, (z || g_t || g_h)> - rhs_next = rlc alpha resAll`, where `resAll` stacks:
   - (i) folded linear relation `<lane_f, z> - sum (c_a^2 - 1) h_{a,a} - sum (c_a c_b) h_{a,b} - rhs`,
   - (ii) inner commitment fold `A z - (t_0 + sum_{b>=1} c_b t_b)`,
   - (iii) outer commitment `B_t g_t - u_1` (when `commit_t`), and
   - (iv) outer commitment `B_h g_h - u_2` (when `commit_h`).
   Over the field `K m71`, if any of the four relations fails, at most `M - 1` distinct challenges
   `alpha` satisfy `<lane_next, next_u> = rhs_next`.
2. **Degree-2 Folded Linear Identity & Multivariate Schwartz-Zippel over `(C_{28, 9})^{r-1}`**:
   Proves `folded_linear_poly_identity` and `outerLab_fold_multivar_28_9_sound`: if `<lane, u> ≠ rhs`,
   then across all `|C_{28, 9}|^{r-1}` challenge tuples `(c_1, ..., c_{r-1})`, strictly fewer than
   `2^-129` satisfy the folded linear identity (`2 / |C_{28, 9}| < 2^-129` for every arity `r >= 2`).
   Composes with `buildNextLane_rlc_sound` into `outerLab_round_sound`. That is one draw of the
   tuple; the verifier accepts any of 64 fold nonces, and the figure with them counted is `2^-123`
   (`LaBinius71Reduction.outerLab_fold_grind64_sound`, `outerLab_grind64_not_below_2_124`).
3. **3-Copy JL Trace-Functional Binding (`jl_trace_3copy_sound`, `deg2_gamma_batch_sound`)**:
   Proves that if `p (mod p61) ≠ Pi u (mod p61)`, at most `1 / p61^3 < 2^-182` of `beta` triples
   in `(Fp61^{256})^3` satisfy all three trace equations `Tr(v_t) = <beta_t, p>`, and batching with
   degree-2 `gamma_t ∈ S_3 ⊆ K m71` (`|S_3| = p61^3 > 2^182`) has error at most `1 / p61^3 < 2^-182`.
4. **$\Phi_{71}$ Trace-Zero Hyperplane Lift Geometry & Multi-Ring Norm Extraction**:
   - Proves exact integer projection identity
     `sq 71 (fun i => 71 * v i - sumR 71 v) = 71 * (71 * sq 71 v - (sumR 71 v)^2) ≤ 71^2 * sq 71 v`
     (`||pi_{H_0}(v)||_2^2 = ||v||_2^2 - (sum v_i)^2 / 71 ≤ ||v||_2^2`), shift invariance modulo
     `Phi_71`, and norm minimality of `pi_{H_0}(v)`.
   - Proves multi-ring `OuterLab` extraction bounds (`multi_ring_outer_lab_sis_bound`, matching
     `outer_lab_sis_bound_sq`, and `outer_commit_diff_bound`, matching `bo_sq = 4 * z_proven_sq`),
     proving the `Phi_71` power-basis operator-norm ceiling `113 >= 46 + 8*sqrt(70)` directly from
     `C_{28, 9}`'s proved `||c||_1 = 46` and `||c||_2^2 = 64` (`mulPhi71_sq_le_113`), and the
     `Standard128` ceiling `124` from `||c||_1 <= 52`, `||c||_2^2 <= 74` (`mulPhi71_sq_le_124`). The
     extraction bounds and the schedule check below are stated at `113` only.
5. **Real Deployed `OuterLabPlan` Schedules (`nv = 16, 20, 24`) Checked as Concrete Inputs**:
   Feeds all six deployed `OuterLabPlan` schedules (`norm1_mask1280` and `generalfp` at
   `nv = 16, 20, 24`) into `planSoundnessCheck`, proving round chaining, exact `beta_a_sq` and
   `beta_o_sq`, no wraparound `< (p61/2)^2`, and `delta_0 ≤ 1.0045` (`Everyday80` Module-SIS, ~86 bits
   quantum / ~98 bits classical Core-SVP) on every matrix of every round.
-/

namespace Dsig.Crypto.OuterLabSound

set_option autoImplicit false

open Dsig.Piop Dsig.BinField Dsig.Spine Dsig.Crypto.OuterWrap Dsig.Crypto.TailExtraction
open CommRingOps LawfulCommRing

/-! ## 0. Pure list helpers (ring-independent) -/

/-- Split a flat list of `r * rankA` elements into `r` rows of length `rankA`. -/
def chunkRows {A : Type} (rankA : Nat) : Nat → List A → List (List A)
  | 0, _ => []
  | r + 1, xs => xs.take rankA :: chunkRows rankA r (xs.drop rankA)

theorem chunkRows_flatten {A : Type} (rankA : Nat) : ∀ (r : Nat) (xs : List A),
    xs.length = r * rankA → (chunkRows rankA r xs).flatten = xs
  | 0, xs, h => by
      have : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
      subst this; rfl
  | r + 1, xs, h => by
      simp only [chunkRows, List.flatten_cons]
      have hdrop : (xs.drop rankA).length = r * rankA := by
        rw [List.length_drop, h, Nat.succ_mul]; omega
      rw [chunkRows_flatten rankA r (xs.drop rankA) hdrop, List.take_append_drop]

theorem chunkRows_mem_length {A : Type} (rankA : Nat) : ∀ (r : Nat) (xs : List A),
    xs.length = r * rankA → ∀ row ∈ chunkRows rankA r xs, row.length = rankA
  | 0, _, _, _, hmem => by simp [chunkRows] at hmem
  | r + 1, xs, h, row, hmem => by
      simp only [chunkRows, List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · rw [List.length_take, h, Nat.succ_mul]; omega
      · have hdrop : (xs.drop rankA).length = r * rankA := by
          rw [List.length_drop, h, Nat.succ_mul]; omega
        exact chunkRows_mem_length rankA r (xs.drop rankA) hdrop row hrest

/-- Cartesian power `S^k` as a list of length-`k` lists. -/
def tupleList {A : Type} (S : List A) : Nat → List (List A)
  | 0 => [[]]
  | k + 1 => S.flatMap fun a => (tupleList S k).map (a :: ·)

private theorem sum_replicate_nat (n c : Nat) : (List.replicate n c).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

theorem tupleList_length {A : Type} (S : List A) : ∀ k, (tupleList S k).length = S.length ^ k
  | 0 => rfl
  | k + 1 => by
      simp only [tupleList, List.length_flatMap]
      have hmap : (S.map fun a => ((tupleList S k).map (a :: ·)).length)
          = List.replicate S.length (S.length ^ k) := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp [tupleList_length S k]
      rw [hmap, sum_replicate_nat, Nat.pow_succ, Nat.mul_comm]

theorem tupleList_mem_length {A : Type} (S : List A) : ∀ k xs, xs ∈ tupleList S k → xs.length = k
  | 0, xs, h => by simp [tupleList] at h; subst h; rfl
  | k + 1, xs, h => by
      simp only [tupleList, List.mem_flatMap, List.mem_map] at h
      obtain ⟨_, _, rest, hrest, rfl⟩ := h
      simp [tupleList_mem_length S k rest hrest]

private theorem filter_map_cons_len {A : Type} (a : A) (p : List A → Bool) :
    ∀ (L : List (List A)), ((L.map (a :: ·)).filter p).length = (L.filter fun xs => p (a :: xs)).length
  | [] => rfl
  | xs :: rest => by
      simp only [List.map_cons, List.filter_cons]
      cases p (a :: xs) <;> simp [filter_map_cons_len a p rest]

private theorem filter_flatMap_cons_len {A : Type} (p : List A → Bool) (L : List (List A)) :
    ∀ (S : List A), ((S.flatMap fun a => L.map (a :: ·)).filter p).length
      = (S.map fun a => (L.filter fun xs => p (a :: xs)).length).sum
  | [] => rfl
  | a :: as => by
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons,
        filter_map_cons_len, filter_flatMap_cons_len p L as]

private theorem sum_filter_comm {A : Type} (p : A → List A → Bool) :
    ∀ (L1 : List A) (L2 : List (List A)),
      (L1.map fun a => (L2.filter fun xs => p a xs).length).sum
        = (L2.map fun xs => (L1.filter fun a => p a xs).length).sum
  | [], L2 => by
      simp only [List.map_nil, List.sum_nil]
      induction L2 with
      | nil => rfl
      | cons _ rest ih =>
          rw [List.map_cons, List.sum_cons, List.filter_nil, List.length_nil, Nat.zero_add, ← ih]
  | a :: as, L2 => by
      simp only [List.map_cons, List.sum_cons, sum_filter_comm p as L2]
      have hcons : ∀ xs, ((a :: as).filter fun x => p x xs).length
          = (if p a xs then 1 else 0) + (as.filter fun x => p x xs).length := by
        intro xs
        simp only [List.filter_cons]
        cases p a xs <;> simp <;> omega
      have hstep : ∀ (M : List (List A)),
          (M.filter fun xs => p a xs).length + (M.map fun xs => (as.filter fun x => p x xs).length).sum
            = (M.map fun xs => ((a :: as).filter fun x => p x xs).length).sum := by
        intro M; induction M with
        | nil => simp
        | cons xs rest ih =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hcons xs, List.filter_cons]
            cases hpa : p a xs <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      exact hstep L2

theorem filter_tupleList_swap {A : Type} (S : List A) (k : Nat) (p : List A → Bool) :
    ((tupleList S (k + 1)).filter p).length
      = ((tupleList S k).map fun xs => (S.filter fun a => p (a :: xs)).length).sum := by
  change ((S.flatMap fun a => (tupleList S k).map (a :: ·)).filter p).length = _
  rw [filter_flatMap_cons_len p (tupleList S k) S]
  exact sum_filter_comm (fun a xs => p (a :: xs)) S (tupleList S k)

private theorem sum_map_le_const {A : Type} (L : List A) (f : A → Nat) (c : Nat)
    (h : ∀ x ∈ L, f x ≤ c) : (L.map f).sum ≤ L.length * c := by
  induction L with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := h a List.mem_cons_self
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      omega

private theorem pow_pos_nat (b : Nat) (hb : 0 < b) : ∀ k, 0 < b ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => Nat.mul_pos (pow_pos_nat b hb k) hb

/-! ## 1. Vector, matrix, and radix-recomposition algebra over `LawfulCommRing` -/

section LinAlg

variable {R : Type} [CommRingOps R]

def vscale (c : R) (v : List R) : List R := v.map (mul c)
def vneg (v : List R) : List R := v.map neg
def vsub (u v : List R) : List R := vadd u (vneg v)

def vpad (len : Nat) (v : List R) : List R :=
  (v ++ List.replicate len zero).take len

def matVec (M : List (List R)) (x : List R) : List R :=
  M.map fun row => rdot row x

def matComb : List R → List (List R) → List R
  | [], _ => []
  | _, [] => []
  | w :: ws, row :: rows => vadd (vscale w row) (matComb ws rows)

def flatScale (ws radix : List R) : List R :=
  ws.flatMap fun w => vscale w radix

def recompBlocks (radix : List R) : Nat → List R → List R
  | 0, _ => []
  | k + 1, g => rdot radix (g.take radix.length) :: recompBlocks radix k (g.drop radix.length)

def powsFrom (a : R) : R → Nat → List R
  | _, 0 => []
  | cur, n + 1 => cur :: powsFrom a (mul cur a) n

/-- Commitment message for inner commitments `t = A u_b`. -/
inductive TCommitMsg (R : Type) where
  | outer (u1 : List R)
  | direct (ts : List (List R))

/-- Cross-term message for quadratic terms `h_{a,b}`. -/
inductive HCommitMsg (R : Type) where
  | outer (u2 : List R)
  | direct (hs : List R)

/-- Diagonal cross-term multipliers `c_a^2 - 1` for `c_1, ..., c_{r-1}`. -/
def hDiagCoeffs (cs : List R) : List R :=
  cs.map fun c => sub (mul c c) one

/-- Off-diagonal cross-term multipliers `c_a * c_b` for `0 <= a < b < r`. -/
def hCrossCoeffs : List R → List R
  | [] => []
  | c :: cs => cs.map (mul c) ++ hCrossCoeffs cs

/-- All `r(r+1)/2 - 1` cross-term multipliers in `outer_lab.rs` order. -/
def hCoeffs (cs : List R) : List R :=
  hDiagCoeffs cs ++ hCrossCoeffs (one :: cs)

def evalFoldedRhs (rhs : R) (hs cs : List R) : R :=
  add rhs (rdot (hCoeffs cs) hs)

def foldBlocks (blocks : List (List R)) (cs : List R) : List R :=
  matComb (one :: cs) blocks

def foldCommitsDirect (cs : List R) (ts : List (List R)) : List R :=
  matComb (one :: cs) ts

/-- Non-dependent shape helpers for `TCommitMsg` / `HCommitMsg`. -/
def TCommitMsg.expectedGtLen (tMsg : TCommitMsg R) (arity rankA digits : Nat) : Nat :=
  match tMsg with
  | .outer _ => arity * rankA * digits
  | .direct _ => 0

def TCommitMsg.rankOUsed (tMsg : TCommitMsg R) (rankO : Nat) : Nat :=
  match tMsg with
  | .outer _ => rankO
  | .direct _ => 0

def TCommitMsg.resolveRows (tMsg : TCommitMsg R) (radix : List R) (arity rankA : Nat) (gt : List R) : List (List R) :=
  match tMsg with
  | .outer _ => chunkRows rankA arity (recompBlocks radix (arity * rankA) gt)
  | .direct ts => ts

def TCommitMsg.shapeOk (tMsg : TCommitMsg R) (Bt : List (List R)) (rankA rankO : Nat) : Prop :=
  match tMsg with
  | .outer u1 => Bt.length = rankO ∧ u1.length = rankO
  | .direct ts => ∀ t ∈ ts, t.length = rankA

def HCommitMsg.expectedGhLen (hMsg : HCommitMsg R) (numH digits : Nat) : Nat :=
  match hMsg with
  | .outer _ => numH * digits
  | .direct _ => 0

def HCommitMsg.rankOUsed (hMsg : HCommitMsg R) (rankO : Nat) : Nat :=
  match hMsg with
  | .outer _ => rankO
  | .direct _ => 0

def HCommitMsg.shapeOk (hMsg : HCommitMsg R) (Bh : List (List R)) (rankO : Nat) : Prop :=
  match hMsg with
  | .outer u2 => Bh.length = rankO ∧ u2.length = rankO
  | .direct _ => True

def HCommitMsg.resolveVal (hMsg : HCommitMsg R) (radix : List R) (numH : Nat) (gh : List R) : List R :=
  match hMsg with
  | .outer _ => recompBlocks radix numH gh
  | .direct hs => hs

theorem hCrossCoeffs_length_of_len : ∀ (cs1 cs2 : List R),
    cs1.length = cs2.length → (hCrossCoeffs cs1).length = (hCrossCoeffs cs2).length
  | [], [], _ => rfl
  | _ :: cs1, _ :: cs2, h => by
      have h' := Nat.succ.inj h
      simp [hCrossCoeffs, h', hCrossCoeffs_length_of_len cs1 cs2 h']

/-- Honest block inner product `<lane, u> = sum_{b < r} <lane_b, u_b>`. -/
def vdotBlocks : List (List R) → List (List R) → R
  | [], _ => zero
  | _, [] => zero
  | l :: ls, u :: us => add (rdot l u) (vdotBlocks ls us)

def honestHDiag (ls us : List (List R)) : List R :=
  List.zipWith rdot ls.tail us.tail

def honestHCross : List (List R) → List (List R) → List R
  | [], _ => []
  | _, [] => []
  | l :: ls, u :: us =>
      List.zipWith (fun l' u' => add (rdot l u') (rdot l' u)) ls us ++ honestHCross ls us

def honestH (ls us : List (List R)) : List R :=
  honestHDiag ls us ++ honestHCross ls us

theorem honestHCross_length : ∀ (ls us : List (List R)),
    ls.length = us.length → (honestHCross ls us).length = (hCrossCoeffs (List.replicate ls.length (zero : R))).length
  | [], [], _ => rfl
  | _ :: ls, _ :: us, h => by
      have h' := Nat.succ.inj h
      simp [honestHCross, hCrossCoeffs, List.replicate_succ, h', honestHCross_length ls us h']

end LinAlg

section LawfulLinAlg

variable {R : Type} [LawfulCommRing R]
local instance : Std.Associative (CommRingOps.add (R := R)) := ⟨LawfulCommRing.add_assoc⟩
local instance : Std.Commutative (CommRingOps.add (R := R)) := ⟨LawfulCommRing.add_comm⟩
local instance : Std.Associative (CommRingOps.mul (R := R)) := ⟨LawfulCommRing.mul_assoc⟩
local instance : Std.Commutative (CommRingOps.mul (R := R)) := ⟨LawfulCommRing.mul_comm⟩

theorem rdot_vneg : ∀ (a b : List R), rdot (vneg a) b = neg (rdot a b)
  | [], _ => by show (zero : R) = neg zero; exact (neg_zero R).symm
  | _ :: _, [] => by show (zero : R) = neg zero; exact (neg_zero R).symm
  | a :: as, b :: bs => by
      show add (mul (neg a) b) (rdot (vneg as) bs) = neg (add (mul a b) (rdot as bs))
      rw [rdot_vneg as bs, neg_mul, neg_add]

theorem rdot_vsub (u v x : List R) : rdot (vsub u v) x = sub (rdot u x) (rdot v x) := by
  unfold vsub
  rw [rdot_vadd, rdot_vneg, sub_eq_add_neg]

theorem rdot_comm : ∀ (a b : List R), rdot a b = rdot b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      show add (mul a b) (rdot as bs) = add (mul b a) (rdot bs as)
      rw [mul_comm, rdot_comm as bs]

theorem rdot_vadd_right (x a b : List R) : rdot x (vadd a b) = add (rdot x a) (rdot x b) := by
  rw [rdot_comm, rdot_vadd, rdot_comm a x, rdot_comm b x]

theorem rdot_vscale_right (c : R) (x b : List R) : rdot x (vscale c b) = mul c (rdot x b) := by
  rw [rdot_comm, vscale, rdot_scale, rdot_comm]

theorem rdot_vsub_right (x a b : List R) : rdot x (vsub a b) = sub (rdot x a) (rdot x b) := by
  rw [rdot_comm, rdot_vsub, rdot_comm a x, rdot_comm b x]

theorem rdot_matComb : ∀ (ws : List R) (M : List (List R)) (x : List R),
    rdot (matComb ws M) x = rdot ws (matVec M x)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | w :: ws, row :: rows, x => by
      show rdot (vadd (vscale w row) (matComb ws rows)) x = add (mul w (rdot row x)) (rdot ws (matVec rows x))
      rw [rdot_vadd, vscale, rdot_scale, rdot_matComb ws rows x]

theorem rdot_append_left : ∀ (a b g : List R),
    rdot (a ++ b) g = add (rdot a (g.take a.length)) (rdot b (g.drop a.length))
  | [], b, g => by
      show rdot b g = add zero (rdot b g)
      rw [zero_add]
  | a :: as, b, [] => by
      simp only [List.take_nil, List.drop_nil, rdot_nil_right]
      exact (add_zero zero).symm
  | a :: as, b, x :: xs => by
      show add (mul a x) (rdot (as ++ b) xs)
        = add (add (mul a x) (rdot as (xs.take as.length))) (rdot b (xs.drop as.length))
      rw [rdot_append_left as b xs, add_assoc]

theorem rdot_append_exact (a b x y : List R) (ha : a.length = x.length) :
    rdot (a ++ b) (x ++ y) = add (rdot a x) (rdot b y) := by
  rw [rdot_append_left, ha, List.take_left, List.drop_left]

theorem rdot_replicate_zero : ∀ (n : Nat) (x : List R), rdot (List.replicate n zero) x = zero
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: xs => by
      show add (mul (zero : R) _) (rdot (List.replicate n zero) xs) = zero
      rw [zero_mul, rdot_replicate_zero n xs, add_zero]

private theorem rdot_take_left : ∀ (len : Nat) (a b : List R), b.length ≤ len → rdot (a.take len) b = rdot a b
  | 0, _, [], _ => by simp [rdot_nil_right]
  | 0, _, _ :: _, hb => by simp at hb
  | _ + 1, [], _, _ => rfl
  | _ + 1, _ :: _, [], _ => rfl
  | k + 1, a0 :: as, b0 :: bs, hb => by
      show add (mul a0 b0) (rdot (as.take k) bs) = add (mul a0 b0) (rdot as bs)
      rw [rdot_take_left k as bs (by simp at hb; omega)]

private theorem rdot_take_right_self : ∀ (u w : List R), rdot u (w.take u.length) = rdot u w
  | [], _ => rfl
  | _ :: _, [] => rfl
  | u0 :: us, w0 :: ws => by
      show add (mul u0 w0) (rdot us (ws.take us.length)) = add (mul u0 w0) (rdot us ws)
      rw [rdot_take_right_self us ws]

theorem rdot_vpad (len : Nat) (v x : List R) (hx : x.length ≤ len) :
    rdot (vpad len v) x = rdot v x := by
  unfold vpad
  rw [rdot_take_left len _ x hx, rdot_append_left, rdot_replicate_zero, add_zero, rdot_take_right_self]

theorem vpad_length (len : Nat) (v : List R) : (vpad len v).length = len := by
  unfold vpad
  rw [List.length_take, List.length_append, List.length_replicate]
  omega

theorem rdot_flatScale : ∀ (ws radix g : List R),
    rdot (flatScale ws radix) g = rdot ws (recompBlocks radix ws.length g)
  | [], _, _ => rfl
  | w :: ws, radix, g => by
      show rdot (vscale w radix ++ flatScale ws radix) g
        = add (mul w (rdot radix (g.take radix.length))) (rdot ws (recompBlocks radix ws.length (g.drop radix.length)))
      have hlen : (vscale w radix).length = radix.length := List.length_map ..
      rw [rdot_append_left, hlen, vscale, rdot_scale, rdot_flatScale ws radix (g.drop radix.length)]

theorem rdot_powsFrom (a : R) : ∀ (start : R) (xs : List R),
    rdot (powsFrom a start xs.length) xs = mul start (rlc a xs)
  | start, [] => by
      show (zero : R) = mul start zero
      rw [mul_zero]
  | start, x :: xs => by
      show add (mul start x) (rdot (powsFrom a (mul start a) xs.length) xs)
        = mul start (add x (mul a (rlc a xs)))
      rw [rdot_powsFrom a (mul start a) xs, left_distrib, mul_assoc]

theorem rlc_append (a : R) : ∀ (xs ys : List R),
    rlc a (xs ++ ys) = add (rlc a xs) (mul (npow a xs.length) (rlc a ys))
  | [], ys => by
      show rlc a ys = add zero (mul one (rlc a ys))
      rw [one_mul, zero_add]
  | x :: xs, ys => by
      show add x (mul a (rlc a (xs ++ ys)))
        = add (add x (mul a (rlc a xs))) (mul (mul a (npow a xs.length)) (rlc a ys))
      rw [rlc_append a xs ys, left_distrib, add_assoc, mul_assoc]

theorem rdot_foldCommitsDirect (alphaA : List R) :
    ∀ (fullCs : List R) (ts : List (List R)),
      (∀ t ∈ ts, t.length = alphaA.length) →
      rdot alphaA (matComb fullCs ts) = rdot (fullCs.flatMap fun cb => vscale cb alphaA) ts.flatten
  | [], _, _ => by simp only [matComb, List.flatMap_nil]; exact rdot_nil_right alphaA
  | _ :: _, [], _ => by simp only [matComb, List.flatten_nil, rdot_nil_right]
  | cb :: cbs, t :: ts, hlen => by
      have ht : t.length = alphaA.length := hlen t List.mem_cons_self
      have hts : ∀ x ∈ ts, x.length = alphaA.length := fun x hx => hlen x (List.mem_cons_of_mem _ hx)
      have hvs : (vscale cb alphaA).length = t.length := by rw [vscale, List.length_map, ht]
      simp only [matComb, List.flatMap_cons, List.flatten_cons]
      rw [rdot_vadd_right, rdot_vscale_right, rdot_append_exact _ _ _ _ hvs,
        vscale, rdot_scale, rdot_foldCommitsDirect alphaA cbs ts hts]

/-! ## 2. Exact `build_next_lane` formalization (`outer_lab.rs:906-1098`) & RLC soundness -/

/-- Exact Lean model of `outer_lab.rs::build_next_lane` (`outer_lab.rs:906-1098`). -/
def buildNextLane
    (A Bt Bh : List (List R))
    (laneBlocks : List (List R))
    (rhs : R)
    (tMsg : TCommitMsg R)
    (hMsg : HCommitMsg R)
    (cs radix : List R)
    (alpha : R)
    (bw rankA rankO : Nat) : List R × R :=
  let laneF := foldBlocks laneBlocks cs
  let alphaA := powsFrom alpha alpha rankA
  let powAfterA := npow alpha (1 + rankA)
  let (rhsAfterT, laneGt) :=
    match tMsg with
    | .outer u1 =>
        let aBt := powsFrom alpha powAfterA rankO
        let lT := (cs.length + 1) * rankA * radix.length
        let negCA := (one :: cs).flatMap fun cb => vscale cb alphaA
        let lgt := vsub (matComb aBt Bt) (flatScale negCA radix)
        (rdot aBt u1, vpad lT lgt)
    | .direct ts =>
        (rdot alphaA (foldCommitsDirect cs ts), [])
  let powAfterT :=
    match tMsg with
    | .outer _ => npow alpha (1 + rankA + rankO)
    | .direct _ => powAfterA
  let (rhsLin, rhsAfterH, laneGh) :=
    match hMsg with
    | .outer u2 =>
        let aBh := powsFrom alpha powAfterT rankO
        let lH := (hCoeffs cs).length * radix.length
        let lgh := vsub (matComb aBh Bh) (flatScale (hCoeffs cs) radix)
        (rhs, rdot aBh u2, vpad lH lgh)
    | .direct hs =>
        (evalFoldedRhs rhs hs cs, zero, [])
  let laneZ := vpad bw (vadd laneF (matComb alphaA A))
  let laneNext := laneZ ++ laneGt ++ laneGh
  let rhsNext := add (add rhsLin rhsAfterT) rhsAfterH
  (laneNext, rhsNext)

/-- The four simultaneous residual vectors checked by `buildNextLane`. -/
def roundResiduals
    (A Bt Bh : List (List R))
    (laneBlocks : List (List R))
    (rhs : R)
    (tMsg : TCommitMsg R)
    (hMsg : HCommitMsg R)
    (cs radix : List R)
    (rankA : Nat)
    (z gt gh : List R) : List R :=
  let laneF := foldBlocks laneBlocks cs
  let hVal := hMsg.resolveVal radix (hCoeffs cs).length gh
  let resLin := sub (rdot laneF z) (evalFoldedRhs rhs hVal cs)
  let tRows := tMsg.resolveRows radix (cs.length + 1) rankA gt
  let resA := vsub (matVec A z) (foldCommitsDirect cs tRows)
  let resBt := match tMsg with
    | .outer u1 => vsub (matVec Bt gt) u1
    | .direct _ => []
  let resBh := match hMsg with
    | .outer u2 => vsub (matVec Bh gh) u2
    | .direct _ => []
  [resLin] ++ resA ++ resBt ++ resBh

private theorem length_recompBlocks (radix : List R) : ∀ k g, (recompBlocks radix k g).length = k
  | 0, _ => rfl
  | k + 1, g => by simp [recompBlocks, length_recompBlocks radix k]

private theorem length_vadd_eq_max : ∀ (a b : List R), (vadd a b).length = max a.length b.length
  | [], b => by simp [vadd]
  | _ :: _, [] => by simp [vadd]
  | _ :: as, _ :: bs => by simp [vadd, length_vadd_eq_max as bs]

private theorem length_vsub_eq_max (a b : List R) : (vsub a b).length = max a.length b.length := by
  unfold vsub vneg
  rw [length_vadd_eq_max, List.length_map]

private theorem length_matComb_le (ws : List R) (M : List (List R)) (k : Nat)
    (hM : ∀ r ∈ M, r.length = k) : (matComb ws M).length ≤ k := by
  induction ws generalizing M with
  | nil => simp [matComb]
  | cons w ws ih =>
      cases M with
      | nil => simp [matComb]
      | cons row rows =>
          have hr : row.length = k := hM row List.mem_cons_self
          have hrs := ih rows (fun r hr' => hM r (List.mem_cons_of_mem _ hr'))
          simp only [matComb, length_vadd_eq_max, vscale, List.length_map, hr]
          omega

private theorem length_powsFrom (a : R) : ∀ (s : R) (n : Nat), (powsFrom a s n).length = n
  | _, 0 => rfl
  | s, n + 1 => by simp [powsFrom, length_powsFrom a (mul s a) n]

private theorem length_flatMap_vscale (v : List R) :
    ∀ (l : List R), (l.flatMap fun cb => vscale cb v).length = l.length * v.length
  | [] => by simp
  | _ :: as => by
      rw [List.flatMap_cons, List.length_append, vscale, List.length_map,
        length_flatMap_vscale v as, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem roundResiduals_length
    (A Bt Bh : List (List R)) (laneBlocks : List (List R)) (rhs : R)
    (tMsg : TCommitMsg R) (hMsg : HCommitMsg R) (cs radix : List R)
    (rankA rankO : Nat) (z gt gh : List R)
    (hA : A.length = rankA)
    (hBt : tMsg.shapeOk Bt rankA rankO)
    (hBh : hMsg.shapeOk Bh rankO) :
    (roundResiduals A Bt Bh laneBlocks rhs tMsg hMsg cs radix rankA z gt gh).length
      = 1 + rankA + tMsg.rankOUsed rankO + hMsg.rankOUsed rankO := by
  unfold roundResiduals
  simp only [List.length_append, List.length_singleton]
  have hResALen : (vsub (matVec A z) (foldCommitsDirect cs (tMsg.resolveRows radix (cs.length + 1) rankA gt))).length = rankA := by
    rw [length_vsub_eq_max, show (matVec A z).length = rankA by simp [matVec, hA]]
    have hfc : (foldCommitsDirect cs (tMsg.resolveRows radix (cs.length + 1) rankA gt)).length ≤ rankA := by
      apply length_matComb_le
      cases tMsg with
      | outer _ => exact chunkRows_mem_length rankA (cs.length + 1) _ (length_recompBlocks radix _ _)
      | direct ts => exact hBt
    omega
  have hBtL : (match tMsg with | .outer u1 => vsub (matVec Bt gt) u1 | .direct _ => []).length
      = tMsg.rankOUsed rankO := by
    cases tMsg with
    | direct _ => rfl
    | outer u1 =>
        simp only [TCommitMsg.shapeOk] at hBt
        rw [length_vsub_eq_max, show (matVec Bt gt).length = rankO by simp [matVec, hBt.1], hBt.2, Nat.max_self]
        rfl
  have hBhL : (match hMsg with | .outer u2 => vsub (matVec Bh gh) u2 | .direct _ => []).length
      = hMsg.rankOUsed rankO := by
    cases hMsg with
    | direct _ => rfl
    | outer u2 =>
        simp only [HCommitMsg.shapeOk] at hBh
        rw [length_vsub_eq_max, show (matVec Bh gh).length = rankO by simp [matVec, hBh.1], hBh.2, Nat.max_self]
        rfl
  rw [hResALen, hBtL, hBhL]

/-- **Main algebraic identity of `build_next_lane`.**
Across all four outer/direct modes, `<lane_next, (z || gt || gh)> - rhs_next` equals
`rlc alpha (roundResiduals ...)`! -/
theorem buildNextLane_dot_sub_rhs_eq_rlc
    (A Bt Bh : List (List R))
    (laneBlocks : List (List R))
    (rhs : R)
    (tMsg : TCommitMsg R)
    (hMsg : HCommitMsg R)
    (cs radix : List R)
    (alpha : R)
    (bw rankA rankO : Nat)
    (z gt gh : List R)
    (hA : A.length = rankA)
    (hz : z.length = bw)
    (hgt : gt.length = tMsg.expectedGtLen (cs.length + 1) rankA radix.length)
    (hgh : gh.length = hMsg.expectedGhLen (hCoeffs cs).length radix.length)
    (hBt : tMsg.shapeOk Bt rankA rankO)
    (hBh : hMsg.shapeOk Bh rankO) :
    let (laneNext, rhsNext) := buildNextLane A Bt Bh laneBlocks rhs tMsg hMsg cs radix alpha bw rankA rankO
    sub (rdot laneNext (z ++ gt ++ gh)) rhsNext
      = rlc alpha (roundResiduals A Bt Bh laneBlocks rhs tMsg hMsg cs radix rankA z gt gh) := by
  dsimp only [buildNextLane, roundResiduals]
  have hA_mv : (matVec A z).length = rankA := by simp [matVec, hA]
  have hResALen : (vsub (matVec A z) (foldCommitsDirect cs (tMsg.resolveRows radix (cs.length + 1) rankA gt))).length = rankA := by
    rw [length_vsub_eq_max, hA_mv]
    have hfc : (foldCommitsDirect cs (tMsg.resolveRows radix (cs.length + 1) rankA gt)).length ≤ rankA := by
      apply length_matComb_le
      cases tMsg with
      | outer _ => exact chunkRows_mem_length rankA (cs.length + 1) _ (length_recompBlocks radix _ _)
      | direct ts => exact hBt
    omega
  have hsplit : ∀ (lz lgt lgh : List R),
      lz.length = z.length → lgt.length = gt.length →
      rdot (lz ++ lgt ++ lgh) (z ++ gt ++ gh) = add (add (rdot lz z) (rdot lgt gt)) (rdot lgh gh) := by
    intro lz lgt lgh hlz hlgt
    rw [rdot_append_exact (lz ++ lgt) lgh (z ++ gt) gh (by simp [hlz, hlgt]),
      rdot_append_exact lz lgt z gt hlz]
  have hrlc1 : ∀ x : R, rlc alpha [x] = x := fun x => by
    change add x (mul alpha zero) = x; rw [mul_zero, add_zero]
  have hp1 : npow alpha 1 = alpha := by show mul alpha one = alpha; rw [mul_one]
  cases tMsg with
  | outer u1 =>
    simp only [TCommitMsg.expectedGtLen] at hgt
    simp only [TCommitMsg.shapeOk] at hBt
    rcases hBt with ⟨hBtLen, hu1Len⟩
    have hlenFlat : ((one :: cs).flatMap fun cb => vscale cb (powsFrom alpha alpha rankA)).length
        = (cs.length + 1) * rankA := by
      rw [length_flatMap_vscale, length_powsFrom, List.length_cons]
    have hrecLen : (recompBlocks radix ((cs.length + 1) * rankA) gt).length = (cs.length + 1) * rankA :=
      length_recompBlocks radix _ _
    have hChunk : rdot ((one :: cs).flatMap fun cb => vscale cb (powsFrom alpha alpha rankA))
        (recompBlocks radix ((cs.length + 1) * rankA) gt)
        = rdot (powsFrom alpha alpha rankA)
            (foldCommitsDirect cs (chunkRows rankA (cs.length + 1)
              (recompBlocks radix ((cs.length + 1) * rankA) gt))) := by
      have hcr := rdot_foldCommitsDirect (powsFrom alpha alpha rankA) (one :: cs)
        (chunkRows rankA (cs.length + 1) (recompBlocks radix ((cs.length + 1) * rankA) gt))
        (fun t ht => by
          rw [length_powsFrom]
          exact chunkRows_mem_length rankA (cs.length + 1) _ hrecLen t ht)
      rw [chunkRows_flatten rankA (cs.length + 1) _ hrecLen] at hcr
      exact hcr.symm
    have hResBtLen : (vsub (matVec Bt gt) u1).length = rankO := by
      rw [length_vsub_eq_max, show (matVec Bt gt).length = rankO by simp [matVec, hBtLen], hu1Len, Nat.max_self]
    have hlz : (vpad bw (vadd (foldBlocks laneBlocks cs) (matComb (powsFrom alpha alpha rankA) A))).length = z.length := by
      rw [vpad_length, hz]
    have hlgt : (vpad ((cs.length + 1) * rankA * radix.length)
        (vsub (matComb (powsFrom alpha (npow alpha (1 + rankA)) rankO) Bt)
          (flatScale ((one :: cs).flatMap fun cb => vscale cb (powsFrom alpha alpha rankA)) radix))).length = gt.length := by
      rw [vpad_length, hgt]
    cases hMsg with
    | outer u2 =>
      simp only [HCommitMsg.expectedGhLen, HCommitMsg.shapeOk, HCommitMsg.resolveVal] at hgh hBh ⊢
      rcases hBh with ⟨hBhLen, hu2Len⟩
      have hResBhLen : (vsub (matVec Bh gh) u2).length = rankO := by
        rw [length_vsub_eq_max, show (matVec Bh gh).length = rankO by simp [matVec, hBhLen], hu2Len, Nat.max_self]
      rw [hsplit _ _ _ hlz hlgt,
        rdot_vpad bw _ z (Nat.le_of_eq hz), rdot_vpad _ _ gt (Nat.le_of_eq hgt),
        rdot_vpad _ _ gh (Nat.le_of_eq hgh),
        rdot_vadd, rdot_matComb, rdot_vsub, rdot_matComb, rdot_flatScale,
        rdot_vsub, rdot_matComb, rdot_flatScale, hlenFlat, hChunk,
        rlc_append, rlc_append, rlc_append]
      simp only [List.length_append, List.length_singleton, hResALen, hResBtLen]
      rw [hrlc1, hp1,
        ← rdot_powsFrom alpha alpha _,
        ← rdot_powsFrom alpha (npow alpha (1 + rankA)) _,
        ← rdot_powsFrom alpha (npow alpha (1 + rankA + rankO)) _,
        hResALen, hResBtLen, hResBhLen,
        rdot_vsub_right, rdot_vsub_right, rdot_vsub_right]
      simp only [TCommitMsg.resolveRows, evalFoldedRhs]
      field_alg
    | direct hs =>
      simp only [HCommitMsg.expectedGhLen, HCommitMsg.resolveVal] at hgh ⊢
      rw [hsplit _ _ _ hlz hlgt,
        rdot_vpad bw _ z (Nat.le_of_eq hz), rdot_vpad _ _ gt (Nat.le_of_eq hgt),
        rdot_vadd, rdot_matComb, rdot_vsub, rdot_matComb, rdot_flatScale,
        hlenFlat, hChunk, List.append_nil, rlc_append, rlc_append]
      simp only [List.length_append, List.length_singleton, hResALen]
      rw [hrlc1, hp1,
        ← rdot_powsFrom alpha alpha _,
        ← rdot_powsFrom alpha (npow alpha (1 + rankA)) _,
        hResALen, hResBtLen, rdot_vsub_right, rdot_vsub_right]
      simp only [TCommitMsg.resolveRows, rdot]
      field_alg
  | direct ts =>
    simp only [TCommitMsg.expectedGtLen] at hgt
    have hgt_nil : gt = [] := List.eq_nil_of_length_eq_zero hgt
    subst hgt_nil
    have hlz : (vpad bw (vadd (foldBlocks laneBlocks cs) (matComb (powsFrom alpha alpha rankA) A))).length = z.length := by
      rw [vpad_length, hz]
    cases hMsg with
    | outer u2 =>
      simp only [HCommitMsg.expectedGhLen, HCommitMsg.shapeOk, HCommitMsg.resolveVal] at hgh hBh ⊢
      rcases hBh with ⟨hBhLen, hu2Len⟩
      have hResBhLen : (vsub (matVec Bh gh) u2).length = rankO := by
        rw [length_vsub_eq_max, show (matVec Bh gh).length = rankO by simp [matVec, hBhLen], hu2Len, Nat.max_self]
      rw [hsplit _ _ _ hlz rfl,
        rdot_vpad bw _ z (Nat.le_of_eq hz), rdot_vpad _ _ gh (Nat.le_of_eq hgh),
        rdot_vadd, rdot_matComb, rdot_vsub, rdot_matComb, rdot_flatScale,
        List.append_nil, rlc_append, rlc_append]
      simp only [List.length_append, List.length_singleton, hResALen]
      rw [hrlc1, hp1,
        ← rdot_powsFrom alpha alpha _,
        ← rdot_powsFrom alpha (npow alpha (1 + rankA)) _,
        hResALen, hResBhLen, rdot_vsub_right, rdot_vsub_right]
      simp only [evalFoldedRhs, rdot]
      field_alg
    | direct hs =>
      simp only [HCommitMsg.expectedGhLen, HCommitMsg.resolveVal] at hgh ⊢
      have hgh_nil : gh = [] := List.eq_nil_of_length_eq_zero hgh
      subst hgh_nil
      rw [hsplit _ _ _ hlz rfl, rdot_vpad bw _ z (Nat.le_of_eq hz), rdot_vadd, rdot_matComb,
        List.append_nil, List.append_nil, rlc_append]
      simp only [List.length_singleton]
      rw [hrlc1, hp1, ← rdot_powsFrom alpha alpha _, hResALen, rdot_vsub_right]
      simp only [rdot]
      field_alg

/-- **Completeness of `build_next_lane`**. -/
theorem buildNextLane_complete
    (A Bt Bh : List (List R)) (laneBlocks : List (List R)) (rhs : R)
    (tMsg : TCommitMsg R) (hMsg : HCommitMsg R) (cs radix : List R)
    (alpha : R) (bw rankA rankO : Nat) (z gt gh : List R)
    (hA : A.length = rankA) (hz : z.length = bw)
    (hgt : gt.length = tMsg.expectedGtLen (cs.length + 1) rankA radix.length)
    (hgh : gh.length = hMsg.expectedGhLen (hCoeffs cs).length radix.length)
    (hBt : tMsg.shapeOk Bt rankA rankO) (hBh : hMsg.shapeOk Bh rankO)
    (hall : ∀ e ∈ roundResiduals A Bt Bh laneBlocks rhs tMsg hMsg cs radix rankA z gt gh, e = zero) :
    let (laneNext, rhsNext) := buildNextLane A Bt Bh laneBlocks rhs tMsg hMsg cs radix alpha bw rankA rankO
    rdot laneNext (z ++ gt ++ gh) = rhsNext := by
  have h := buildNextLane_dot_sub_rhs_eq_rlc A Bt Bh laneBlocks rhs tMsg hMsg cs radix alpha
    bw rankA rankO z gt gh hA hz hgt hgh hBt hBh
  dsimp only at h ⊢
  have hrlc0 : ∀ (l : List R), (∀ e ∈ l, e = zero) → rlc alpha l = zero := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
        intro hx
        show add x (mul alpha (rlc alpha xs)) = zero
        rw [hx x List.mem_cons_self, ih (fun e he => hx e (List.mem_cons_of_mem _ he)), mul_zero, add_zero]
  rw [hrlc0 _ hall] at h
  exact eq_of_sub_eq_zero h

/-! ## 3. Degree-2 folded linear identity & multivariate Schwartz-Zippel over `(C_{28, 9})^{r-1}` -/

private theorem rdot_head_comb (l0 u0 : List R) :
    ∀ (cs : List R) (ls us : List (List R)),
      ls.length = cs.length → us.length = cs.length →
      add (rdot l0 (matComb cs us)) (rdot (matComb cs ls) u0)
        = rdot cs (List.zipWith (fun l' u' => add (rdot l0 u') (rdot l' u0)) ls us)
  | [], [], [], _, _ => by simp [matComb, rdot, rdot_nil_right, add_zero]
  | c :: cs, l :: ls, u :: us, hl, hu => by
      simp only [matComb, List.zipWith_cons_cons, rdot]
      rw [rdot_vadd_right, rdot_vscale_right, rdot_vadd, vscale, rdot_scale,
        ← rdot_head_comb l0 u0 cs ls us (Nat.succ.inj hl) (Nat.succ.inj hu)]
      field_alg

private theorem folded_dot_expand_gen :
    ∀ (cs : List R) (ls us : List (List R)),
      ls.length = cs.length → us.length = cs.length →
      rdot (matComb cs ls) (matComb cs us)
        = add (rdot (cs.map fun c => mul c c) (List.zipWith rdot ls us))
              (rdot (hCrossCoeffs cs) (honestHCross ls us))
  | [], [], [], _, _ => by simp [matComb, hCrossCoeffs, honestHCross, rdot, add_zero]
  | c :: cs, l :: ls, u :: us, hl, hu => by
      have hl' := Nat.succ.inj hl
      have hu' := Nat.succ.inj hu
      have hlenZip : (cs.map (mul c)).length
          = (List.zipWith (fun l' u' => add (rdot l u') (rdot l' u)) ls us).length := by
        simp [hl', hu']
      simp only [matComb, List.map_cons, List.zipWith_cons_cons, hCrossCoeffs, honestHCross]
      rw [rdot_vadd, rdot_vadd_right, rdot_vadd_right,
        vscale, rdot_scale, rdot_vscale_right, rdot_vscale_right, rdot_scale,
        folded_dot_expand_gen cs ls us hl' hu',
        rdot_append_exact _ _ _ _ hlenZip,
        rdot_scale c cs (List.zipWith (fun l' u' => add (rdot l u') (rdot l' u)) ls us),
        ← rdot_head_comb l u cs ls us hl' hu']
      simp only [rdot]
      field_alg

private theorem rdot_sq_eq_sum_plus_diag :
    ∀ (cs : List R) (ds : List R),
      cs.length = ds.length →
      rdot (cs.map fun c => mul c c) ds
        = add (rdot (List.replicate ds.length one) ds) (rdot (hDiagCoeffs cs) ds)
  | [], [], _ => by simp [hDiagCoeffs, rdot, add_zero]
  | c :: cs, d :: ds, hlen => by
      simp only [List.map_cons, hDiagCoeffs, List.length_cons, List.replicate_succ, rdot]
      rw [rdot_sq_eq_sum_plus_diag cs ds (Nat.succ.inj hlen)]
      field_alg

private theorem rdot_ones_zip_eq_vdotBlocks :
    ∀ (ls us : List (List R)), ls.length = us.length →
      rdot (List.replicate (List.zipWith rdot ls us).length one) (List.zipWith rdot ls us)
        = vdotBlocks ls us
  | [], [], _ => rfl
  | l :: ls, u :: us, hlen => by
      simp only [List.zipWith_cons_cons, List.length_cons, List.replicate_succ, rdot, vdotBlocks]
      rw [one_mul, rdot_ones_zip_eq_vdotBlocks ls us (Nat.succ.inj hlen)]

/-- **Exact degree-2 folded linear residual identity.** -/
theorem folded_linear_poly_identity
    (l0 u0 : List R) (ls us : List (List R)) (rhs : R) (hVal cs : List R)
    (hl : ls.length = cs.length) (hu : us.length = cs.length) :
    sub (rdot (foldBlocks (l0 :: ls) cs) (foldBlocks (u0 :: us) cs)) (evalFoldedRhs rhs hVal cs)
      = add (sub (vdotBlocks (l0 :: ls) (u0 :: us)) rhs)
            (rdot (hCoeffs cs) (vsub (honestH (l0 :: ls) (u0 :: us)) hVal)) := by
  unfold foldBlocks evalFoldedRhs honestH honestHDiag
  have h1 := folded_dot_expand_gen (one :: cs) (l0 :: ls) (u0 :: us)
    (by simp [hl]) (by simp [hu])
  rw [h1]
  simp only [List.map_cons, List.zipWith_cons_cons, List.tail_cons, rdot]
  rw [one_mul, one_mul, rdot_sq_eq_sum_plus_diag cs (List.zipWith rdot ls us) (by simp [hl, hu]),
    rdot_ones_zip_eq_vdotBlocks ls us (by omega)]
  have hlenDiag : (hDiagCoeffs cs).length = (List.zipWith rdot ls us).length := by
    simp [hDiagCoeffs, hl, hu]
  have hsub := rdot_vsub_right (hCoeffs cs)
    (List.zipWith rdot ls us ++ honestHCross (l0 :: ls) (u0 :: us)) hVal
  rw [hsub]
  unfold hCoeffs
  rw [rdot_append_exact _ _ _ _ hlenDiag]
  simp only [vdotBlocks]
  field_alg

/-- Affine polynomial in `k` variables. -/
inductive AffPoly (R : Type) : Nat → Type where
  | const (c : R) : AffPoly R 0
  | cons (coeff : R) {k : Nat} (rest : AffPoly R k) : AffPoly R (k + 1)

def AffPoly.eval {k : Nat} : AffPoly R k → List R → R
  | .const c, _ => c
  | .cons _ rest, [] => rest.eval []
  | .cons a rest, x :: xs => add (mul a x) (rest.eval xs)

def AffPoly.NonZero {k : Nat} : AffPoly R k → Prop
  | .const c => c ≠ zero
  | .cons a rest => a ≠ zero ∨ rest.NonZero

/-- Total-degree `<= 2` polynomial in `k` variables: `a2 * x_0^2 + a1(xs) * x_0 + q0(xs)`. -/
inductive QuadPoly (R : Type) : Nat → Type where
  | const (c : R) : QuadPoly R 0
  | cons (a2 : R) {k : Nat} (a1 : AffPoly R k) (q0 : QuadPoly R k) : QuadPoly R (k + 1)

def QuadPoly.eval {k : Nat} : QuadPoly R k → List R → R
  | .const c, _ => c
  | .cons _ _ q0, [] => q0.eval []
  | .cons a2 a1 q0, x :: xs => add (mul (mul a2 x) x) (add (mul (a1.eval xs) x) (q0.eval xs))

def QuadPoly.NonZero {k : Nat} : QuadPoly R k → Prop
  | .const c => c ≠ zero
  | .cons a2 a1 q0 => a2 ≠ zero ∨ a1.NonZero ∨ q0.NonZero

def affOfList : List R → (k : Nat) → R → AffPoly R k
  | _, 0, c0 => .const c0
  | [], k + 1, c0 => .cons zero (affOfList [] k c0)
  | a :: as, k + 1, c0 => .cons a (affOfList as k c0)

theorem affOfList_eval (c0 : R) : ∀ (lin : List R) (k : Nat) (xs : List R),
    lin.length = k → xs.length = k → (affOfList lin k c0).eval xs = add (rdot lin xs) c0
  | [], 0, [], _, _ => by simp [affOfList, AffPoly.eval, rdot, zero_add]
  | a :: as, k + 1, x :: xs, hl, hx => by
      simp only [affOfList, AffPoly.eval, rdot]
      rw [affOfList_eval c0 as k xs (Nat.succ.inj hl) (Nat.succ.inj hx), add_assoc]

def foldResidualQuadPoly (deltaLin : R) : (k : Nat) → List R → List R → List R → QuadPoly R k
  | 0, _, _, _ => .const deltaLin
  | k + 1, dDiag, d0, dCross =>
      let a2 := dDiag.headD zero
      let c0 := d0.headD zero
      let row := dCross.take k
      let restCross := dCross.drop k
      .cons a2 (affOfList row k c0)
        (foldResidualQuadPoly (sub deltaLin a2) k dDiag.tail d0.tail restCross)

theorem foldResidualQuadPoly_eval : ∀ (k : Nat) (deltaLin : R) (dDiag d0 dCross cs : List R),
    dDiag.length = k → d0.length = k → cs.length = k →
    dCross.length = (hCrossCoeffs cs).length →
    (foldResidualQuadPoly deltaLin k dDiag d0 dCross).eval cs
      = add deltaLin
          (add (rdot (hDiagCoeffs cs) dDiag)
               (add (rdot cs d0) (rdot (hCrossCoeffs cs) dCross)))
  | 0, deltaLin, [], [], dCross, [], _, _, _, _ => by
      simp [foldResidualQuadPoly, QuadPoly.eval, hDiagCoeffs, hCrossCoeffs, rdot, add_zero]
  | k + 1, deltaLin, d :: ds, b0 :: bs0, dCross, x :: xs, hd, hb0, hcs, hcr => by
      have hd' := Nat.succ.inj hd
      have hb0' := Nat.succ.inj hb0
      have hxs : xs.length = k := Nat.succ.inj hcs
      have hcr_len : (hCrossCoeffs (x :: xs)).length = k + (hCrossCoeffs xs).length := by
        simp [hCrossCoeffs, hxs]
      have hrow : (dCross.take k).length = k := by
        rw [List.length_take, hcr, hcr_len]; omega
      have hdrop : (dCross.drop k).length = (hCrossCoeffs xs).length := by
        rw [List.length_drop, hcr, hcr_len]; omega
      simp only [foldResidualQuadPoly, QuadPoly.eval, List.headD_cons, List.tail_cons]
      rw [affOfList_eval b0 (dCross.take k) k xs hrow hxs,
        foldResidualQuadPoly_eval k (sub deltaLin d) ds bs0 (dCross.drop k) xs hd' hb0' hxs hdrop]
      simp only [hDiagCoeffs, hCrossCoeffs, List.map_cons, rdot]
      rw [rdot_append_left, List.length_map, hxs, rdot_scale,
        rdot_comm (dCross.take k) xs]
      field_alg

theorem foldResidualQuadPoly_nonzero_of_deltaLin :
    ∀ (k : Nat) (deltaLin : R) (dDiag d0 dCross : List R),
      deltaLin ≠ zero → (foldResidualQuadPoly deltaLin k dDiag d0 dCross).NonZero
  | 0, deltaLin, _, _, _, hne => hne
  | k + 1, deltaLin, dDiag, d0, dCross, hne => by
      simp only [foldResidualQuadPoly, QuadPoly.NonZero]
      by_cases ha2 : dDiag.headD zero = zero
      · right; right
        apply foldResidualQuadPoly_nonzero_of_deltaLin k (sub deltaLin (dDiag.headD zero))
        rw [ha2, sub_zero]
        exact hne
      · left; exact ha2

end LawfulLinAlg

section DomainTheorems

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
local instance : Std.Associative (CommRingOps.add (R := R)) := ⟨LawfulCommRing.add_assoc⟩
local instance : Std.Commutative (CommRingOps.add (R := R)) := ⟨LawfulCommRing.add_comm⟩
local instance : Std.Associative (CommRingOps.mul (R := R)) := ⟨LawfulCommRing.mul_assoc⟩
local instance : Std.Commutative (CommRingOps.mul (R := R)) := ⟨LawfulCommRing.mul_comm⟩

/-- **RLC Soundness of `build_next_lane`** over any integral domain (instantiated at `K m71`). -/
theorem buildNextLane_rlc_sound
    (A Bt Bh : List (List R)) (laneBlocks : List (List R)) (rhs : R)
    (tMsg : TCommitMsg R) (hMsg : HCommitMsg R) (cs radix : List R)
    (bw rankA rankO : Nat) (z gt gh : List R)
    (hA : A.length = rankA) (hz : z.length = bw)
    (hgt : gt.length = tMsg.expectedGtLen (cs.length + 1) rankA radix.length)
    (hgh : gh.length = hMsg.expectedGhLen (hCoeffs cs).length radix.length)
    (hBt : tMsg.shapeOk Bt rankA rankO) (hBh : hMsg.shapeOk Bh rankO)
    (hfail : ∃ e ∈ roundResiduals A Bt Bh laneBlocks rhs tMsg hMsg cs radix rankA z gt gh, e ≠ zero)
    (S : List R) (hS : S.Nodup) :
    (S.filter fun alpha =>
      let nr := buildNextLane A Bt Bh laneBlocks rhs tMsg hMsg cs radix alpha bw rankA rankO
      decide (rdot nr.1 (z ++ gt ++ gh) = nr.2)).length
      ≤ (roundResiduals A Bt Bh laneBlocks rhs tMsg hMsg cs radix rankA z gt gh).length - 1 := by
  have hpos : 0 < (roundResiduals A Bt Bh laneBlocks rhs tMsg hMsg cs radix rankA z gt gh).length := by
    rw [roundResiduals_length A Bt Bh laneBlocks rhs tMsg hMsg cs radix rankA rankO z gt gh hA hBt hBh]
    omega
  let res := roundResiduals A Bt Bh laneBlocks rhs tMsg hMsg cs radix rankA z gt gh
  have hfilter :
      (S.filter fun alpha =>
        let nr := buildNextLane A Bt Bh laneBlocks rhs tMsg hMsg cs radix alpha bw rankA rankO
        decide (rdot nr.1 (z ++ gt ++ gh) = nr.2))
      = S.filter fun alpha => decide ((⟨res⟩ : UniPoly R).eval alpha = zero) := by
    apply List.filter_congr
    intro alpha _
    apply decide_eq_decide.mpr
    have heq := buildNextLane_dot_sub_rhs_eq_rlc A Bt Bh laneBlocks rhs tMsg hMsg cs radix alpha
      bw rankA rankO z gt gh hA hz hgt hgh hBt hBh
    dsimp only at heq
    show rdot (buildNextLane A Bt Bh laneBlocks rhs tMsg hMsg cs radix alpha bw rankA rankO).1 (z ++ gt ++ gh)
        = (buildNextLane A Bt Bh laneBlocks rhs tMsg hMsg cs radix alpha bw rankA rankO).2
      ↔ rlc alpha res = zero
    rw [← heq, LawfulIntegralDomain.sub_eq_zero_iff]
  rw [hfilter]
  exact schwartzZippel_roots_le_deg (res.length - 1) ⟨res⟩ S hS (by dsimp; omega) hfail

omit [DecidableEq R] in
private theorem affPoly_eval_zero_of_not_nonzero :
    ∀ {k : Nat} (a : AffPoly R k), ¬ a.NonZero → ∀ xs, a.eval xs = zero
  | 0, .const c, h, _ => by
      have : c = zero := Classical.byContradiction fun hne => h hne
      exact this
  | _ + 1, .cons c rest, h, xs => by
      have hc : c = zero := Classical.byContradiction fun hne => h (Or.inl hne)
      have hrest : ¬ rest.NonZero := fun hr => h (Or.inr hr)
      cases xs with
      | nil => exact affPoly_eval_zero_of_not_nonzero rest hrest []
      | cons x xs' =>
          show add (mul c x) (rest.eval xs') = zero
          rw [hc, zero_mul, zero_add, affPoly_eval_zero_of_not_nonzero rest hrest xs']

/-- **Multivariate affine Schwartz-Zippel over `S^k`**. -/
theorem affPoly_sz_bound (S : List R) (hS : S.Nodup) :
    ∀ {k : Nat} (p : AffPoly R k), p.NonZero →
      ((tupleList S k).filter fun xs => decide (p.eval xs = zero)).length * S.length ≤ S.length ^ k
  | 0, .const c, hne => by
      have hf : ((tupleList S 0).filter fun xs => decide ((AffPoly.const c).eval xs = zero)) = [] := by
        simp [tupleList, AffPoly.eval, show c ≠ zero from hne]
      rw [hf]; simp
  | k + 1, .cons a rest, hne => by
      have hrew : ((tupleList S (k + 1)).filter fun xs => decide ((AffPoly.cons a rest).eval xs = zero)).length
          = ((tupleList S k).map fun xs =>
              (S.filter fun x => decide (add (mul a x) (rest.eval xs) = zero)).length).sum :=
        filter_tupleList_swap S k (fun xs => decide ((AffPoly.cons a rest).eval xs = zero))
      rw [hrew]
      by_cases ha : a = zero
      · subst ha
        have hr : rest.NonZero := hne.resolve_left (fun h => h rfl)
        have hih := affPoly_sz_bound S hS rest hr
        have hstep : ∀ (L : List (List R)),
            (L.map fun xs => (S.filter fun x => decide (add (mul zero x) (rest.eval xs) = zero)).length).sum
            = (L.filter fun xs => decide (rest.eval xs = zero)).length * S.length := by
          intro L; induction L with
          | nil => simp
          | cons xs l ih =>
              simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
              have hzero : ∀ x : R, add (mul zero x) (rest.eval xs) = rest.eval xs := fun x => by
                rw [zero_mul, zero_add]
              by_cases hz : rest.eval xs = zero
              · have hf : (S.filter fun x => decide (add (mul zero x) (rest.eval xs) = zero)) = S :=
                  List.filter_eq_self.mpr (fun x _ => decide_eq_true (by rw [hzero x, hz]))
                rw [hf, decide_eq_true hz]
                simp only [↓reduceIte, List.length_cons]
                rw [Nat.succ_mul, Nat.add_comm]
              · have hf : (S.filter fun x => decide (add (mul zero x) (rest.eval xs) = zero)) = [] :=
                  List.filter_eq_nil_iff.mpr (fun x _ => by rw [hzero x]; exact decide_eq_false hz |> fun e => by simp [e])
                rw [hf, decide_eq_false hz]
                simp
        rw [hstep, Nat.mul_right_comm, Nat.pow_succ]
        exact Nat.mul_le_mul_right S.length hih
      · have h1 : ∀ xs ∈ tupleList S k,
            (S.filter fun x => decide (add (mul a x) (rest.eval xs) = zero)).length ≤ 1 := by
          intro xs _
          let q : UniPoly R := ⟨[rest.eval xs, a]⟩
          have hfeq : (S.filter fun x => decide (add (mul a x) (rest.eval xs) = zero))
              = S.filter fun x => decide (q.eval x = zero) := by
            apply List.filter_congr; intro x _
            apply decide_eq_decide.mpr
            show add (mul a x) (rest.eval xs) = zero ↔ add (rest.eval xs) (mul x (add a (mul x zero))) = zero
            rw [mul_zero, add_zero, mul_comm x a, add_comm]
          rw [hfeq]
          exact schwartzZippel_roots_le_deg 1 q S hS (by simp [q]) ⟨a, by simp [q], ha⟩
        have hsum := sum_map_le_const (tupleList S k) _ 1 h1
        rw [tupleList_length, Nat.mul_one] at hsum
        rw [Nat.pow_succ]
        exact Nat.mul_le_mul_right S.length hsum

private theorem quad_case_a1_nonzero (S : List R) (hS : S.Nodup) {k : Nat}
    (a1 : AffPoly R k) (q0 : QuadPoly R k) (ha1 : a1.NonZero) :
    ((tupleList S k).map fun xs =>
        (S.filter fun x => decide (add (mul (mul zero x) x) (add (mul (a1.eval xs) x) (q0.eval xs)) = zero)).length).sum
      * S.length ≤ 2 * S.length ^ (k + 1) := by
  have hzero2 : ∀ (x : R) (xs : List R),
      add (mul (mul zero x) x) (add (mul (a1.eval xs) x) (q0.eval xs))
        = add (mul (a1.eval xs) x) (q0.eval xs) := fun x xs => by
    rw [zero_mul, zero_mul, zero_add]
  have haff := affPoly_sz_bound S hS a1 ha1
  have hbound : ∀ (L : List (List R)),
      (L.map fun xs =>
        (S.filter fun x => decide (add (mul (mul zero x) x) (add (mul (a1.eval xs) x) (q0.eval xs)) = zero)).length).sum
      ≤ (L.filter fun xs => decide (a1.eval xs = zero)).length * S.length + L.length := by
    intro L; induction L with
    | nil => simp
    | cons xs l ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
        by_cases hz : a1.eval xs = zero
        · have hle := List.length_filter_le (fun x => decide (add (mul (mul zero x) x)
              (add (mul (a1.eval xs) x) (q0.eval xs)) = zero)) S
          rw [decide_eq_true hz]
          simp only [↓reduceIte, List.length_cons, Nat.succ_mul]
          omega
        · have hle1 : (S.filter fun x => decide (add (mul (mul zero x) x)
              (add (mul (a1.eval xs) x) (q0.eval xs)) = zero)).length ≤ 1 := by
            let q : UniPoly R := ⟨[q0.eval xs, a1.eval xs]⟩
            have hfeq : (S.filter fun x => decide (add (mul (mul zero x) x)
                  (add (mul (a1.eval xs) x) (q0.eval xs)) = zero))
                = S.filter fun x => decide (q.eval x = zero) := by
              apply List.filter_congr; intro x _
              apply decide_eq_decide.mpr
              rw [hzero2 x xs]
              show add (mul (a1.eval xs) x) (q0.eval xs) = zero
                ↔ add (q0.eval xs) (mul x (add (a1.eval xs) (mul x zero))) = zero
              rw [mul_zero, add_zero, mul_comm x, add_comm]
            rw [hfeq]
            exact schwartzZippel_roots_le_deg 1 q S hS (by simp [q]) ⟨a1.eval xs, by simp [q], hz⟩
          rw [decide_eq_false hz]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
  have hb := hbound (tupleList S k)
  rw [tupleList_length] at hb
  have hmul : (((tupleList S k).filter fun xs => decide (a1.eval xs = zero)).length * S.length + S.length ^ k) * S.length
      ≤ 2 * S.length ^ (k + 1) := by
    rw [Nat.add_mul, Nat.pow_succ, Nat.two_mul]
    have := Nat.mul_le_mul_right S.length haff
    omega
  exact Nat.le_trans (Nat.mul_le_mul_right S.length hb) hmul

/-- **Multivariate total-degree `<= 2` Schwartz-Zippel over `S^k`**. -/
theorem quadPoly_sz_bound (S : List R) (hS : S.Nodup) :
    ∀ {k : Nat} (p : QuadPoly R k), p.NonZero →
      ((tupleList S k).filter fun xs => decide (p.eval xs = zero)).length * S.length ≤ 2 * S.length ^ k
  | 0, .const c, hne => by
      have hf : ((tupleList S 0).filter fun xs => decide ((QuadPoly.const c).eval xs = zero)) = [] := by
        simp [tupleList, QuadPoly.eval, show c ≠ zero from hne]
      rw [hf]; simp
  | k + 1, .cons a2 a1 q0, hne => by
      have hrew : ((tupleList S (k + 1)).filter fun xs => decide ((QuadPoly.cons a2 a1 q0).eval xs = zero)).length
          = ((tupleList S k).map fun xs =>
              (S.filter fun x => decide (add (mul (mul a2 x) x) (add (mul (a1.eval xs) x) (q0.eval xs)) = zero)).length).sum :=
        filter_tupleList_swap S k (fun xs => decide ((QuadPoly.cons a2 a1 q0).eval xs = zero))
      rw [hrew]
      by_cases ha2 : a2 = zero
      · subst ha2
        by_cases ha1 : a1.NonZero
        · exact quad_case_a1_nonzero S hS a1 q0 ha1
        · have hq0 : q0.NonZero := (hne.resolve_left (fun h => h rfl)).resolve_left ha1
          have ha1z : ∀ xs, a1.eval xs = zero := affPoly_eval_zero_of_not_nonzero a1 ha1
          have hih := quadPoly_sz_bound S hS q0 hq0
          have hstep : ∀ (L : List (List R)),
              (L.map fun xs =>
                (S.filter fun x => decide (add (mul (mul zero x) x) (add (mul (a1.eval xs) x) (q0.eval xs)) = zero)).length).sum
              = (L.filter fun xs => decide (q0.eval xs = zero)).length * S.length := by
            intro L; induction L with
            | nil => simp
            | cons xs l ih =>
                simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
                have hsimp : ∀ x : R, add (mul (mul zero x) x) (add (mul (a1.eval xs) x) (q0.eval xs))
                    = q0.eval xs := fun x => by
                  rw [zero_mul, zero_mul, zero_add, ha1z xs, zero_mul, zero_add]
                by_cases hz : q0.eval xs = zero
                · have hf : (S.filter fun x => decide (add (mul (mul zero x) x)
                      (add (mul (a1.eval xs) x) (q0.eval xs)) = zero)) = S :=
                    List.filter_eq_self.mpr (fun x _ => decide_eq_true (by rw [hsimp x, hz]))
                  rw [hf, decide_eq_true hz]
                  simp only [↓reduceIte, List.length_cons]
                  rw [Nat.succ_mul, Nat.add_comm]
                · have hf : (S.filter fun x => decide (add (mul (mul zero x) x)
                      (add (mul (a1.eval xs) x) (q0.eval xs)) = zero)) = [] :=
                    List.filter_eq_nil_iff.mpr (fun x _ => by rw [hsimp x]; exact decide_eq_false hz |> fun e => by simp [e])
                  rw [hf, decide_eq_false hz]
                  simp
          rw [hstep, Nat.mul_right_comm, Nat.pow_succ, ← Nat.mul_assoc]
          exact Nat.mul_le_mul_right S.length hih
      · have h2 : ∀ xs ∈ tupleList S k,
            (S.filter fun x => decide (add (mul (mul a2 x) x) (add (mul (a1.eval xs) x) (q0.eval xs)) = zero)).length ≤ 2 := by
          intro xs _
          let q : UniPoly R := ⟨[q0.eval xs, a1.eval xs, a2]⟩
          have hfeq : (S.filter fun x => decide (add (mul (mul a2 x) x)
                (add (mul (a1.eval xs) x) (q0.eval xs)) = zero))
              = S.filter fun x => decide (q.eval x = zero) := by
            apply List.filter_congr; intro x _
            apply decide_eq_decide.mpr
            have hqeq : q.eval x = add (mul (mul a2 x) x) (add (mul (a1.eval xs) x) (q0.eval xs)) := by
              show add (q0.eval xs) (mul x (add (a1.eval xs) (mul x (add a2 (mul x zero))))) = _
              rw [mul_zero, add_zero, left_distrib]
              ac_rfl
            rw [hqeq]
          rw [hfeq]
          exact schwartzZippel_roots_le_deg 2 q S hS (by simp [q]) ⟨a2, by simp [q], ha2⟩
        have hsum := sum_map_le_const (tupleList S k) _ 2 h2
        rw [tupleList_length] at hsum
        have h1 := Nat.mul_le_mul_right S.length hsum
        have heq : (S.length ^ k * 2) * S.length = 2 * S.length ^ (k + 1) := by
          rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm (S.length ^ k * S.length) 2]
        rw [heq] at h1
        exact h1

/-- **Multi-arity degree-2 folded linear soundness over `S^{r-1}` (general `LawfulIntegralDomain`).** -/
theorem outerLab_fold_multivar_bound
    (S : List R) (hS : S.Nodup)
    (l0 u0 : List R) (ls us : List (List R)) (rhs : R) (hVal : List R)
    (hlu : ls.length = us.length)
    (hh : hVal.length = ls.length + (ls.length + (hCrossCoeffs (List.replicate ls.length (zero : R))).length))
    (hne : vdotBlocks (l0 :: ls) (u0 :: us) ≠ rhs) :
    ((tupleList S ls.length).filter fun cs =>
        decide (rdot (foldBlocks (l0 :: ls) cs) (foldBlocks (u0 :: us) cs) = evalFoldedRhs rhs hVal cs)).length
      * S.length ≤ 2 * S.length ^ ls.length := by
  let k := ls.length
  let deltaLin := sub (vdotBlocks (l0 :: ls) (u0 :: us)) rhs
  have hdl : deltaLin ≠ zero := fun h => hne (eq_of_sub_eq_zero h)
  let diffH := vsub (honestH (l0 :: ls) (u0 :: us)) hVal
  let dDiag := diffH.take k
  let dRest := diffH.drop k
  let d0 := dRest.take k
  let dCross := dRest.drop k
  have hhonLen : (honestH (l0 :: ls) (u0 :: us)).length
      = k + (k + (hCrossCoeffs (List.replicate k (zero : R))).length) := by
    unfold honestH honestHDiag
    simp only [List.tail_cons, List.length_append, List.length_zipWith, hlu, Nat.min_self, honestHCross,
      honestHCross_length ls us hlu, k]
  have hdiffLen : diffH.length = k + (k + (hCrossCoeffs (List.replicate k (zero : R))).length) := by
    unfold diffH
    rw [length_vsub_eq_max, hhonLen, hh, Nat.max_self]
  have hdDiag : dDiag.length = k := by simp [dDiag, hdiffLen]
  have hd0 : d0.length = k := by simp [d0, dRest, hdiffLen]
  let qp := foldResidualQuadPoly deltaLin k dDiag d0 dCross
  have hqpNZ : qp.NonZero := foldResidualQuadPoly_nonzero_of_deltaLin k deltaLin dDiag d0 dCross hdl
  have hmapOne : ∀ (l : List R), l.map (mul (one : R)) = l := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp [one_mul, ih]
  have hfilter :
      ((tupleList S k).filter fun cs =>
        decide (rdot (foldBlocks (l0 :: ls) cs) (foldBlocks (u0 :: us) cs) = evalFoldedRhs rhs hVal cs))
      = (tupleList S k).filter fun cs => decide (qp.eval cs = zero) := by
    apply List.filter_congr
    intro cs hcs
    have hcslen : cs.length = k := tupleList_mem_length S k cs hcs
    apply decide_eq_decide.mpr
    rw [← LawfulIntegralDomain.sub_eq_zero_iff]
    rw [folded_linear_poly_identity l0 u0 ls us rhs hVal cs hcslen.symm (by omega)]
    have hcrEq : (hCrossCoeffs cs).length = (hCrossCoeffs (List.replicate k (zero : R))).length :=
      hCrossCoeffs_length_of_len cs _ (by simp [hcslen])
    have hdCross : dCross.length = (hCrossCoeffs cs).length := by
      simp only [dCross, dRest, List.length_drop, hdiffLen, hcrEq]; omega
    have hqpe := foldResidualQuadPoly_eval k deltaLin dDiag d0 dCross cs hdDiag hd0 hcslen hdCross
    have hrhs_split : rdot (hCoeffs cs) diffH
        = add (rdot (hDiagCoeffs cs) dDiag) (add (rdot cs d0) (rdot (hCrossCoeffs cs) dCross)) := by
      unfold hCoeffs
      rw [rdot_append_left, show (hDiagCoeffs cs).length = k by simp [hDiagCoeffs, hcslen]]
      congr 1
      simp only [hCrossCoeffs, hmapOne]
      rw [rdot_append_left, hcslen]
    rw [hrhs_split, ← hqpe]
  rw [hfilter]
  exact quadPoly_sz_bound S hS qp hqpNZ

end DomainTheorems

/-! ### Instantiation at `K m71` and `chalSet28_9` (`< 2^-129` for every arity `r >= 2`) -/

/-- **Deployed `OuterLab` multi-arity degree-2 fold soundness over `C_{28, 9} ⊆ K m71`.** -/
theorem outerLab_fold_multivar_28_9_sound
    (l0 u0 : List (K m71)) (ls us : List (List (K m71))) (rhs : K m71) (hVal : List (K m71))
    (hlu : ls.length = us.length)
    (hh : hVal.length = ls.length + (ls.length + (hCrossCoeffs (List.replicate ls.length (zero : K m71))).length))
    (hne : vdotBlocks (l0 :: ls) (u0 :: us) ≠ rhs) :
    ((tupleList chalSet28_9 ls.length).filter fun cs =>
        decide (rdot (foldBlocks (l0 :: ls) cs) (foldBlocks (u0 :: us) cs) = evalFoldedRhs rhs hVal cs)).length
      * 2 ^ 129 < chalSet28_9.length ^ ls.length := by
  have hsz := outerLab_fold_multivar_bound chalSet28_9 chalSet28_9_nodup l0 u0 ls us rhs hVal hlu hh hne
  have hstrict : 2 * 2 ^ 129 < chalSet28_9.length := by
    rw [chalSplitSet_length]; exact chalSplit_28_9_strict_bound
  have hpos : 0 < chalSet28_9.length ^ ls.length :=
    pow_pos_nat chalSet28_9.length (by omega) ls.length
  have hmul1 := Nat.mul_le_mul_right (2 ^ 129) hsz
  have hmul2 : (2 * chalSet28_9.length ^ ls.length) * 2 ^ 129
      < chalSet28_9.length ^ ls.length * chalSet28_9.length := by
    have e1 : (2 * chalSet28_9.length ^ ls.length) * 2 ^ 129
        = chalSet28_9.length ^ ls.length * (2 * 2 ^ 129) := by
      rw [Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm (2 ^ 129) 2]
    rw [e1]
    exact Nat.mul_lt_mul_of_pos_left hstrict hpos
  have hlt : (((tupleList chalSet28_9 ls.length).filter fun cs =>
        decide (rdot (foldBlocks (l0 :: ls) cs) (foldBlocks (u0 :: us) cs) = evalFoldedRhs rhs hVal cs)).length
      * 2 ^ 129) * chalSet28_9.length < (chalSet28_9.length ^ ls.length) * chalSet28_9.length := by
    rw [Nat.mul_right_comm]
    exact Nat.lt_of_le_of_lt hmul1 hmul2
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- **Combined per-round `(c, alpha)` soundness over `(C_{28, 9})^{r-1} x S_alpha`.** -/
theorem outerLab_round_sound
    (A Bt Bh : List (List (K m71)))
    (l0 u0 : List (K m71)) (ls us : List (List (K m71))) (rhs : K m71)
    (tMsg : TCommitMsg (K m71)) (hMsg : HCommitMsg (K m71))
    (radix : List (K m71)) (bw rankA rankO : Nat)
    (gt gh : List (K m71) → List (K m71))
    (hVal : List (K m71))
    (hlu : ls.length = us.length)
    (hA : A.length = rankA)
    (hz : ∀ cs, (foldBlocks (u0 :: us) cs).length = bw)
    (hgt : ∀ cs, cs.length = ls.length → (gt cs).length = tMsg.expectedGtLen (cs.length + 1) rankA radix.length)
    (hgh : ∀ cs, cs.length = ls.length → (gh cs).length = hMsg.expectedGhLen (hCoeffs cs).length radix.length)
    (hBt : tMsg.shapeOk Bt rankA rankO) (hBh : hMsg.shapeOk Bh rankO)
    (hhBind : ∀ cs, cs.length = ls.length → hMsg.resolveVal radix (hCoeffs cs).length (gh cs) = hVal)
    (hhLen : hVal.length = ls.length + (ls.length + (hCrossCoeffs (List.replicate ls.length (zero : K m71))).length))
    (hne : vdotBlocks (l0 :: ls) (u0 :: us) ≠ rhs)
    (S_alpha : List (K m71)) (hSa : S_alpha.Nodup) :
    let M := 1 + rankA + tMsg.rankOUsed rankO + hMsg.rankOUsed rankO
    ((pairs (tupleList chalSet28_9 ls.length) S_alpha).filter fun p =>
        let cs := p.1
        let alpha := p.2
        let nr := buildNextLane A Bt Bh (l0 :: ls) rhs tMsg hMsg cs radix alpha bw rankA rankO
        decide (rdot nr.1 (foldBlocks (u0 :: us) cs ++ gt cs ++ gh cs) = nr.2)).length
      * chalSet28_9.length
      ≤ (2 * chalSet28_9.length ^ ls.length) * S_alpha.length
        + (chalSet28_9.length ^ ls.length * (M - 1)) * chalSet28_9.length := by
  dsimp only
  let M := 1 + rankA + tMsg.rankOUsed rankO + hMsg.rankOUsed rankO
  let bad1 : List (K m71) → Bool := fun cs =>
    decide (rdot (foldBlocks (l0 :: ls) cs) (foldBlocks (u0 :: us) cs) = evalFoldedRhs rhs hVal cs)
  let bad2 : List (K m71) → K m71 → Bool := fun cs alpha =>
    let nr := buildNextLane A Bt Bh (l0 :: ls) rhs tMsg hMsg cs radix alpha bw rankA rankO
    decide (rdot nr.1 (foldBlocks (u0 :: us) cs ++ gt cs ++ gh cs) = nr.2)
  have h2stage := two_stage_bad_le S_alpha bad1 bad2 (M - 1) (tupleList chalSet28_9 ls.length) (by
    intro cs hcs hnot1
    have hclen : cs.length = ls.length := tupleList_mem_length chalSet28_9 ls.length cs hcs
    have hneFold : rdot (foldBlocks (l0 :: ls) cs) (foldBlocks (u0 :: us) cs) ≠ evalFoldedRhs rhs hVal cs :=
      of_decide_eq_false hnot1
    have hresLinNe : sub (rdot (foldBlocks (l0 :: ls) cs) (foldBlocks (u0 :: us) cs))
        (evalFoldedRhs rhs (hMsg.resolveVal radix (hCoeffs cs).length (gh cs)) cs) ≠ zero := by
      rw [hhBind cs hclen]
      intro h0
      exact hneFold (eq_of_sub_eq_zero h0)
    have hfail : ∃ e ∈ roundResiduals A Bt Bh (l0 :: ls) rhs tMsg hMsg cs radix rankA
        (foldBlocks (u0 :: us) cs) (gt cs) (gh cs), e ≠ zero :=
      ⟨_, by simp [roundResiduals], hresLinNe⟩
    have hrlc := buildNextLane_rlc_sound A Bt Bh (l0 :: ls) rhs tMsg hMsg cs radix
      bw rankA rankO (foldBlocks (u0 :: us) cs) (gt cs) (gh cs)
      hA (hz cs) (hgt cs hclen) (hgh cs hclen) hBt hBh hfail S_alpha hSa
    rw [roundResiduals_length A Bt Bh (l0 :: ls) rhs tMsg hMsg cs radix rankA rankO _ _ _ hA hBt hBh] at hrlc
    exact hrlc)
  have hle_or :
      ((pairs (tupleList chalSet28_9 ls.length) S_alpha).filter fun p => bad2 p.1 p.2).length
      ≤ ((pairs (tupleList chalSet28_9 ls.length) S_alpha).filter fun p => bad1 p.1 || bad2 p.1 p.2).length := by
    have hmono : ∀ (l : List (List (K m71) × K m71)),
        (l.filter fun p => bad2 p.1 p.2).length ≤ (l.filter fun p => bad1 p.1 || bad2 p.1 p.2).length := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
          simp only [List.filter_cons]
          cases bad1 x.1 <;> cases bad2 x.1 x.2 <;> simp <;> omega
    exact hmono _
  have h1 := outerLab_fold_multivar_bound chalSet28_9 chalSet28_9_nodup l0 u0 ls us rhs hVal hlu hhLen hne
  have hcomb : ((pairs (tupleList chalSet28_9 ls.length) S_alpha).filter fun p => bad2 p.1 p.2).length
      ≤ ((tupleList chalSet28_9 ls.length).filter bad1).length * S_alpha.length
        + chalSet28_9.length ^ ls.length * (M - 1) := by
    rw [tupleList_length] at h2stage
    exact Nat.le_trans hle_or h2stage
  have hmul := Nat.mul_le_mul_right chalSet28_9.length hcomb
  rw [Nat.add_mul, Nat.mul_right_comm ((tupleList chalSet28_9 ls.length).filter bad1).length] at hmul
  exact Nat.le_trans hmul (Nat.add_le_add_right (Nat.mul_le_mul_right S_alpha.length h1) _)

/-! ## 4. 3-Copy JL Trace-Functional Binding (`prove_round0_jl` / `verify_round0_jl`) -/

section TraceJl

def sumFp : List Fp61 → Fp61
  | [] => zero
  | x :: xs => add x (sumFp xs)

/-- `Tr_{R / F_p}(a) = 71 a_0 - sum_{k < 70} a_k`, matching `ring71.rs:344`. -/
def trace71 (a : K m71) : Fp61 :=
  sub (mul (Fp61.ofNat 71) (a.1.getD 0 zero)) (sumFp a.1)

/-- `Tr(1) = 70` in `Fp61`. -/
theorem trace71_one : trace71 (one : K m71) = Fp61.ofNat 70 := by decide +kernel

private theorem trace71_xpow_all :
    (List.range 69).all (fun i => decide (trace71 (xpow (i + 1)) = neg (one : Fp61))) = true := by
  decide +kernel

/-- `Tr(X^k) = -1` for every `1 <= k < 70`. -/
theorem trace71_xpow_nonzero (k : Nat) (h1 : 1 ≤ k) (h2 : k < 70) :
    trace71 (xpow k) = neg (one : Fp61) := by
  have hall := List.all_eq_true.mp trace71_xpow_all (k - 1) (List.mem_range.mpr (by omega))
  have hdec := of_decide_eq_true hall
  rwa [Nat.sub_add_cancel h1] at hdec

/-- Hyperplane zero-count over `B^m`. -/
theorem hyperplane_roots_le {F : Type} [LawfulIntegralDomain F] [DecidableEq F]
    (B : List F) (hB : B.Nodup) :
    ∀ (delta : List F), (∃ d ∈ delta, d ≠ zero) →
      ((tupleList B delta.length).filter fun beta => decide (rdot beta delta = zero)).length * B.length
        ≤ B.length ^ delta.length
  | [], h => by obtain ⟨_, hm, _⟩ := h; simp at hm
  | d :: ds, h => by
      have hrew : ((tupleList B (ds.length + 1)).filter fun beta => decide (rdot beta (d :: ds) = zero)).length
          = ((tupleList B ds.length).map fun bs =>
              (B.filter fun b => decide (add (mul b d) (rdot bs ds) = zero)).length).sum :=
        filter_tupleList_swap B ds.length (fun beta => decide (rdot beta (d :: ds) = zero))
      rw [List.length_cons, hrew]
      by_cases hd : d = zero
      · subst hd
        have hds : ∃ d' ∈ ds, d' ≠ zero := by
          obtain ⟨x, hx, hne⟩ := h
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact absurd rfl hne
          · exact ⟨x, hmem, hne⟩
        have hih := hyperplane_roots_le B hB ds hds
        have hstep : ∀ (L : List (List F)),
            (L.map fun bs => (B.filter fun b => decide (add (mul b zero) (rdot bs ds) = zero)).length).sum
            = (L.filter fun bs => decide (rdot bs ds = zero)).length * B.length := by
          intro L; induction L with
          | nil => simp
          | cons bs l ih =>
              simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
              have hz0 : ∀ b : F, add (mul b zero) (rdot bs ds) = rdot bs ds := fun b => by
                rw [mul_zero, zero_add]
              by_cases hz : rdot bs ds = zero
              · have hf : (B.filter fun b => decide (add (mul b zero) (rdot bs ds) = zero)) = B :=
                  List.filter_eq_self.mpr (fun b _ => decide_eq_true (by rw [hz0 b, hz]))
                rw [hf, decide_eq_true hz]
                simp only [↓reduceIte, List.length_cons]
                rw [Nat.succ_mul, Nat.add_comm]
              · have hf : (B.filter fun b => decide (add (mul b zero) (rdot bs ds) = zero)) = [] :=
                  List.filter_eq_nil_iff.mpr (fun b _ => by rw [hz0 b]; exact decide_eq_false hz |> fun e => by simp [e])
                rw [hf, decide_eq_false hz]
                simp
        rw [hstep, Nat.mul_right_comm, Nat.pow_succ]
        exact Nat.mul_le_mul_right B.length hih
      · have h1 : ∀ bs ∈ tupleList B ds.length,
            (B.filter fun b => decide (add (mul b d) (rdot bs ds) = zero)).length ≤ 1 := by
          intro bs _
          let q : UniPoly F := ⟨[rdot bs ds, d]⟩
          have hfeq : (B.filter fun b => decide (add (mul b d) (rdot bs ds) = zero))
              = B.filter fun b => decide (q.eval b = zero) := by
            apply List.filter_congr; intro b _
            apply decide_eq_decide.mpr
            show add (mul b d) (rdot bs ds) = zero ↔ add (rdot bs ds) (mul b (add d (mul b zero))) = zero
            rw [mul_zero, add_zero, add_comm]
          rw [hfeq]
          exact schwartzZippel_roots_le_deg 1 q B hB (by simp [q]) ⟨d, by simp [q], hd⟩
        have hsum := sum_map_le_const (tupleList B ds.length) _ 1 h1
        rw [tupleList_length, Nat.mul_one] at hsum
        rw [Nat.pow_succ]
        exact Nat.mul_le_mul_right B.length hsum

private theorem filter_pairs_both_length {A B : Type} (p : A → Bool) (q : B → Bool)
    (L1 : List A) (L2 : List B) :
    ((pairs L1 L2).filter fun ab => p ab.1 && q ab.2).length
      = (L1.filter p).length * (L2.filter q).length := by
  induction L1 with
  | nil => simp [pairs]
  | cons a as ih =>
      rw [pairs_cons, List.filter_append, List.length_append, filter_map_pair_length, ih]
      cases hp : p a with
      | false => simp [hp]
      | true => simp [hp, Nat.succ_mul, Nat.add_comm]

theorem p61_cube_gt_2_182 : 2 ^ 182 < p61 ^ 3 := by decide +kernel

private theorem exists_nonzero_of_ne_vsub :
    ∀ (a b : List Fp61), a.length = b.length → a ≠ b → ∃ d ∈ vsub a b, d ≠ zero
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, hne => by
      by_cases hxy : x = y
      · subst hxy
        have hxs : xs ≠ ys := fun h => hne (by rw [h])
        obtain ⟨d, hd, hnz⟩ := exists_nonzero_of_ne_vsub xs ys (Nat.succ.inj hlen) hxs
        exact ⟨d, List.mem_cons_of_mem _ hd, hnz⟩
      · refine ⟨add x (neg y), List.mem_cons_self, fun h0 => ?_⟩
        exact hxy (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h0))

private theorem filter_triples_length {A : Type} (p : A → Bool) (T : List A) :
    ((pairs (pairs T T) T).filter fun tri => p tri.1.1 && p tri.1.2 && p tri.2).length
      = (T.filter p).length ^ 3 := by
  rw [filter_pairs_both_length (fun q => p q.1 && p q.2) p (pairs T T) T,
    filter_pairs_both_length p p T T]
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]

private theorem jl_trace_3copy_sound_aux (B : List Fp61) (hB : B.Nodup) (q : Nat) (hq : B.length = q)
    (m : Nat) (pMod piUMod : List Fp61)
    (hp : pMod.length = m) (hu : piUMod.length = m) (hne : pMod ≠ piUMod) :
    let T := tupleList B m
    let pass1 : List Fp61 → Bool := fun beta => decide (rdot beta piUMod = rdot beta pMod)
    ((pairs (pairs T T) T).filter fun tri => pass1 tri.1.1 && pass1 tri.1.2 && pass1 tri.2).length
      * q ^ 3 ≤ (q ^ m) ^ 3 := by
  intro T pass1
  let delta := vsub piUMod pMod
  have hdLen : delta.length = m := by
    unfold delta; rw [length_vsub_eq_max, hu, hp, Nat.max_self]
  have hdNZ : ∃ d ∈ delta, d ≠ zero := exists_nonzero_of_ne_vsub piUMod pMod (by omega) hne.symm
  have h1 : (T.filter pass1).length * q ≤ q ^ m := by
    have hfilt : T.filter pass1 = (tupleList B delta.length).filter fun beta => decide (rdot beta delta = zero) := by
      show (tupleList B m).filter pass1 = _
      rw [hdLen]
      apply List.filter_congr
      intro beta _
      apply decide_eq_decide.mpr
      show rdot beta piUMod = rdot beta pMod ↔ rdot beta (vsub piUMod pMod) = zero
      rw [rdot_vsub_right, LawfulIntegralDomain.sub_eq_zero_iff]
    rw [hfilt]
    have hhyp := hyperplane_roots_le B hB delta hdNZ
    rw [hq, hdLen] at hhyp
    rw [hdLen]
    exact hhyp
  rw [filter_triples_length pass1 T]
  have hc : (T.filter pass1).length ^ 3 * q ^ 3 = ((T.filter pass1).length * q) ^ 3 := by
    rw [Nat.mul_pow]
  rw [hc]
  exact Nat.pow_le_pow_left h1 3

/-- **3-copy JL trace-functional binding (`prove_round0_jl` / `verify_round0_jl`).**
If `pMod ≠ piUMod` (length-`m` vectors over `Fp61`, `m = 256` in `outer_lab.rs`), then across all
`(Fp61^m)^3` challenge triples `(beta_0, beta_1, beta_2)`, at most `1 / p61^3 < 2^-182` pass all
three checks `<beta_t, piUMod> = <beta_t, pMod>`. -/
theorem jl_trace_3copy_sound (m : Nat) (pMod piUMod : List Fp61)
    (hp : pMod.length = m) (hu : piUMod.length = m) (hne : pMod ≠ piUMod) :
    let T := tupleList Fp61Elems.elems m
    let pass1 : List Fp61 → Bool := fun beta => decide (rdot beta piUMod = rdot beta pMod)
    ((pairs (pairs T T) T).filter fun tri => pass1 tri.1.1 && pass1 tri.1.2 && pass1 tri.2).length
      * p61 ^ 3 ≤ (p61 ^ m) ^ 3 :=
  jl_trace_3copy_sound_aux Fp61Elems.elems Fp61Elems.nodup_elems p61 Fp61Elems.length_elems m pMod piUMod hp hu hne

/-- Embedding a degree-2 challenge `g = (g0, g1, g2) ∈ Fp61^3` into `K m71` (`sample_deg2_71`). -/
def deg2ToK71 (g : Fp61 × Fp61 × Fp61) : K m71 :=
  ⟨[g.1, g.2.1, g.2.2] ++ List.replicate 67 zero, by rw [List.length_append, List.length_replicate]; rfl⟩

theorem deg2ToK71_inj (g1 g2 : Fp61 × Fp61 × Fp61) (h : deg2ToK71 g1 = deg2ToK71 g2) : g1 = g2 := by
  have h' := congrArg Subtype.val h
  simp only [deg2ToK71, List.cons_append, List.nil_append, List.cons.injEq] at h'
  rcases g1 with ⟨a0, a1, a2⟩; rcases g2 with ⟨b0, b1, b2⟩
  simp only at h'
  rw [h'.1, h'.2.1, h'.2.2.1]

/-- **Degree-2 JL trace batching soundness (`|S_3| = p61^3 > 2^182`).** -/
theorem deg2_gamma_batch_sound (errRest errTrace : K m71) (hne : errTrace ≠ zero)
    (S : List (Fp61 × Fp61 × Fp61)) (hS : S.Nodup) :
    (S.filter fun g => decide (add errRest (mul (deg2ToK71 g) errTrace) = zero)).length ≤ 1 := by
  let SK : List (K m71) := S.map deg2ToK71
  have hSK : SK.Nodup := nodup_map_of_inj_on deg2ToK71 S hS (fun a _ b _ h => deg2ToK71_inj a b h)
  let q : UniPoly (K m71) := ⟨[errRest, errTrace]⟩
  have hlen : (S.filter fun g => decide (add errRest (mul (deg2ToK71 g) errTrace) = zero)).length
      = (SK.filter fun x => decide (q.eval x = zero)).length := by
    have hmap : ∀ (L : List (Fp61 × Fp61 × Fp61)),
        (L.filter fun g => decide (add errRest (mul (deg2ToK71 g) errTrace) = zero)).length
        = ((L.map deg2ToK71).filter fun x => decide (q.eval x = zero)).length := by
      intro L; induction L with
      | nil => rfl
      | cons g gs ih =>
          simp only [List.map_cons, List.filter_cons]
          have heq : (add errRest (mul (deg2ToK71 g) errTrace) = zero) ↔ (q.eval (deg2ToK71 g) = zero) := by
            show _ ↔ add errRest (mul (deg2ToK71 g) (add errTrace (mul (deg2ToK71 g) zero))) = zero
            rw [mul_zero, add_zero]
          by_cases h0 : add errRest (mul (deg2ToK71 g) errTrace) = zero
          · simp [h0, heq.mp h0, ih]
          · simp [h0, mt heq.mpr h0, ih]
    exact hmap S
  rw [hlen]
  exact schwartzZippel_roots_le_deg 1 q SK hSK (by simp [q]) ⟨errTrace, by simp [q], hne⟩

end TraceJl

/-! ## 5. $\Phi_{71}$ Trace-Zero Hyperplane Lift Geometry & Multi-Ring Norm Extraction -/

section GeometryAndNorm

private theorem sumR_const_int (c : Int) : ∀ k : Nat, sumR k (fun _ => c) = (k : Int) * c
  | 0 => by simp
  | k + 1 => by
      simp only [sumR_succ, sumR_const_int c k]
      have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul]

/-- **$\Phi_{71}$ trace-zero hyperplane projection identity** (exact over `Int`, cleared of `m^2`):
`||m * v - (sum v) * 1||_2^2 = m * (m * ||v||_2^2 - (sum v)^2)`. -/
theorem phi71_trace_zero_projection_identity (m : Nat) (v : Nat → Int) :
    sq m (fun i => (m : Int) * v i - sumR m v)
      = (m : Int) * ((m : Int) * sq m v - sumR m v * sumR m v) := by
  have h1 : ∀ i, ((m : Int) * v i - sumR m v) * ((m : Int) * v i - sumR m v)
      = ((m : Int) * (m : Int)) * (v i * v i) + (-(2 * ((m : Int) * sumR m v))) * v i
          + sumR m v * sumR m v := fun _ => by field_alg
  unfold sq
  rw [sumR_congr m _ _ (fun i _ => h1 i), sumR_add, sumR_add, sumR_mul_left, sumR_mul_left,
    sumR_const_int]
  field_alg

/-- **$\Phi_{71}$ trace-zero hyperplane norm contraction**:
`||pi_{H_0}(v)||_2^2 ≤ ||v||_2^2` (exact integer form `sq 71 (71 v - sum v) ≤ 71^2 * sq 71 v`). -/
theorem phi71_trace_zero_projection_le (v : Nat → Int) :
    sq 71 (fun i => 71 * v i - sumR 71 v) ≤ 71 * 71 * sq 71 v := by
  have h := phi71_trace_zero_projection_identity 71 v
  have h71cast : ((71 : Nat) : Int) = (71 : Int) := rfl
  simp only [h71cast] at h
  rw [h, Int.mul_sub, Int.mul_assoc]
  have hsq : 0 ≤ sumR 71 v * sumR 71 v := mul_self_nonneg _
  have h71 : 0 ≤ (71 : Int) * (sumR 71 v * sumR 71 v) := Int.mul_nonneg (by omega) hsq
  omega

/-- **Shift invariance modulo $\Phi_{71} = (1, 1, \dots, 1)$**. -/
theorem phi71_trace_zero_shift_invariant (v : Nat → Int) (c : Int) (i : Nat) :
    71 * (v i + c) - sumR 71 (fun j => v j + c) = 71 * v i - sumR 71 v := by
  rw [sumR_add, sumR_const_int c 71, Int.mul_add]
  omega

/-- **Trace-zero projection minimizes lift norm**. -/
theorem phi71_trace_zero_minimizes_norm (v : Nat → Int) (c : Int) :
    sq 71 (fun i => 71 * v i - sumR 71 v) ≤ 71 * 71 * sq 71 (fun i => v i + c) := by
  have hcongr : sq 71 (fun i => 71 * v i - sumR 71 v)
      = sq 71 (fun i => 71 * (v i + c) - sumR 71 (fun j => v j + c)) := by
    unfold sq
    apply sumR_congr; intro i _
    dsimp only
    rw [phi71_trace_zero_shift_invariant v c i]
  rw [hcongr]
  exact phi71_trace_zero_projection_le (fun i => v i + c)

/-! ### Structurally recursive `ceilSqrt` & `ceilLog2X8` (fast in kernel, zero `WellFounded.fix`) -/

/-- Structurally recursive binary search for `isqrt x`: finds `lo` with `lo^2 <= x < (lo+1)^2`
given invariant `lo^2 <= x < hi^2` and `hi - lo <= 2^fuel`. -/
def isqrtBin : Nat → Nat → Nat → Nat → Nat
  | 0, lo, _, _ => lo
  | fuel + 1, lo, hi, x =>
      if lo + 1 ≥ hi then lo
      else
        let mid := (lo + hi) / 2
        if mid * mid ≤ x then isqrtBin fuel mid hi x
        else isqrtBin fuel lo mid x

private theorem isqrtBin_spec : ∀ (fuel lo hi x : Nat),
    lo * lo ≤ x → x < hi * hi → hi - lo ≤ 2 ^ fuel →
    let r := isqrtBin fuel lo hi x
    r * r ≤ x ∧ x < (r + 1) * (r + 1)
  | 0, lo, hi, x, hlo, hhi, hspan => by
      simp only [Nat.pow_zero] at hspan
      have h1 : hi ≤ lo + 1 := by omega
      have h2 : hi * hi ≤ (lo + 1) * (lo + 1) := Nat.mul_le_mul h1 h1
      exact ⟨hlo, Nat.lt_of_lt_of_le hhi h2⟩
  | fuel + 1, lo, hi, x, hlo, hhi, hspan => by
      unfold isqrtBin
      split
      · rename_i hge
        have h2 : hi * hi ≤ (lo + 1) * (lo + 1) := Nat.mul_le_mul hge hge
        exact ⟨hlo, Nat.lt_of_lt_of_le hhi h2⟩
      · rename_i hlt
        dsimp only
        have hpow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by
          rw [Nat.pow_succ, Nat.mul_two]
        split
        · rename_i hmid
          exact isqrtBin_spec fuel ((lo + hi) / 2) hi x hmid hhi (by omega)
        · rename_i hmid
          exact isqrtBin_spec fuel lo ((lo + hi) / 2) x hlo (by omega) (by omega)

/-- Exact structurally recursive `ceil(sqrt(x))` covering all `x < 2^128` (and falling back cleanly
to `Nat.sqrt` beyond `2^128`). Evaluates in milliseconds inside `decide +kernel`. -/
def ceilSqrt (x : Nat) : Nat :=
  let r := if x < 2 ^ 128 then isqrtBin 64 0 (2 ^ 64) x else Nat.sqrt x
  if r * r = x then r else r + 1

theorem le_ceilSqrt_sq (x : Nat) : x ≤ ceilSqrt x * ceilSqrt x := by
  unfold ceilSqrt
  dsimp only
  by_cases hsmall : x < 2 ^ 128
  · simp only [hsmall, ↓reduceIte]
    have hsp := isqrtBin_spec 64 0 (2 ^ 64) x (Nat.zero_le x) (by simpa using hsmall) (by decide)
    dsimp only at hsp
    split
    · rename_i heq; exact Nat.le_of_eq heq.symm
    · exact Nat.le_of_lt hsp.2
  · simp only [hsmall, ↓reduceIte]
    split
    · rename_i heq; exact Nat.le_of_eq heq.symm
    · exact Nat.le_of_lt (Nat.lt_succ_sqrt x)

/-- Exact `ceil(256 * b_sq / 30)` matching `tail.rs::jl_proven_sq`. -/
def jlProvenSq (bSq : Nat) : Nat :=
  (bSq * 256 + 29) / 30

/-- Exact `outer_lab_sis_bound_sq` matching `outer_lab.rs` with `CHAL71_OP2_CEIL = 113`. -/
def outerLabSisBoundSq (zProvenSq inBoundSq arity : Nat) : Nat :=
  let uInSq := jlProvenSq inBoundSq
  let lSqSum := 1 + (arity - 1) * (113 * 113)
  let bFold := ceilSqrt (lSqSum * uInSq)
  let bZ := ceilSqrt zProvenSq
  let beta := bZ + bFold
  beta * beta

/-- Exact outer-commitment SIS squared norm `4 * z_proven_sq` (`outer_lab.rs:385`). -/
def outerCommitSisBoundSq (zProvenSq : Nat) : Nat :=
  4 * zProvenSq

/-- Squared Euclidean lift norm of a vector of `bw` rings (each on `[0, m)`). -/
def sqVec (bw m : Nat) (v : Nat → Nat → Int) : Int :=
  sumR bw (fun j => sq m (v j))

theorem sqVec_nonneg (bw m : Nat) (v : Nat → Nat → Int) : 0 ≤ sqVec bw m v :=
  sumR_nonneg bw _ (fun j _ => sq_nonneg m (v j))

/-- Flatten `bw x m` ring coordinates into one vector of length `bw * m`, preserving `sq`. -/
def flatVec (m : Nat) (v : Nat → Nat → Int) : Nat → Int :=
  fun k => v (k / m) (k % m)

theorem sq_flatVec (m : Nat) (hm : 0 < m) : ∀ (bw : Nat) (v : Nat → Nat → Int),
    sq (bw * m) (flatVec m v) = sqVec bw m v
  | 0, _ => by simp [sq, sqVec]
  | bw + 1, v => by
      have hmul : (bw + 1) * m = bw * m + m := Nat.succ_mul bw m
      unfold sq sqVec
      rw [hmul, sumR_split, sumR_succ]
      have hih : sumR (bw * m) (fun i => flatVec m v i * flatVec m v i) = sqVec bw m v :=
        sq_flatVec m hm bw v
      rw [hih]
      unfold sqVec sq
      congr 1
      apply sumR_congr
      intro i hi
      unfold flatVec
      have hdiv : (bw * m + i) / m = bw := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hi, Nat.zero_add]
      have hmod : (bw * m + i) % m = i := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
      rw [hdiv, hmod]

/-- Bridge `Phi71Chal.vecL1` to `TailExtraction.l1 71` for a 0-padded 70-coefficient lift. -/
def lift71 (v : List Int) : Nat → Int :=
  fun i => if i < 70 then v.getD i 0 else 0

private theorem sumR_natAbs_list : ∀ (v : List Int), v.length ≤ 70 →
    sumR v.length (fun i => ((v.getD i 0).natAbs : Int)) = (vecL1 v : Int)
  | [], _ => rfl
  | x :: xs, hle => by
      rw [List.length_cons, Nat.add_comm xs.length 1, sumR_split 1 xs.length]
      have h0 : sumR 1 (fun i => (((x :: xs).getD i 0).natAbs : Int)) = (x.natAbs : Int) := by
        simp
      have htail : sumR xs.length (fun i => (((x :: xs).getD (1 + i) 0).natAbs : Int))
          = sumR xs.length (fun i => ((xs.getD i 0).natAbs : Int)) := by
        apply sumR_congr; intro i _
        have : 1 + i = i + 1 := Nat.add_comm 1 i
        rw [this]; rfl
      rw [h0, htail, sumR_natAbs_list xs (by simp at hle; omega)]
      simp [vecL1, Int.natCast_add]

theorem l1_lift71_chal28_9 (v : List Int) (hv : v ∈ chalSplit 70 28 9) :
    l1 71 (lift71 v) = 46 := by
  have hlen : v.length = 70 := (chalSplit_mem_bounded 70 28 9 v hv).1
  unfold l1
  rw [sumR_succ]
  have h70 : lift71 v 70 = 0 := by simp [lift71]
  have hcongr : sumR 70 (fun i => ((lift71 v i).natAbs : Int))
      = sumR v.length (fun i => ((v.getD i 0).natAbs : Int)) := by
    rw [hlen]
    apply sumR_congr; intro i hi
    simp [lift71, hi]
  rw [h70, hcongr, sumR_natAbs_list v (by omega), chal28_9_l1_eq v hv]
  rfl

private theorem sumR_sq_list : ∀ (v : List Int), v.length ≤ 70 →
    sumR v.length (fun i => v.getD i 0 * v.getD i 0) = (vecL2Sq v : Int)
  | [], _ => rfl
  | x :: xs, hle => by
      rw [List.length_cons, Nat.add_comm xs.length 1, sumR_split 1 xs.length]
      have h0 : sumR 1 (fun i => (x :: xs).getD i 0 * (x :: xs).getD i 0)
          = ((x.natAbs * x.natAbs : Nat) : Int) := by
        simp [Int.natAbs_mul_self']
      have htail : sumR xs.length (fun i => (x :: xs).getD (1 + i) 0 * (x :: xs).getD (1 + i) 0)
          = sumR xs.length (fun i => xs.getD i 0 * xs.getD i 0) := by
        apply sumR_congr; intro i _
        have : 1 + i = i + 1 := Nat.add_comm 1 i
        rw [this]; rfl
      rw [h0, htail, sumR_sq_list xs (by simp at hle; omega)]
      simp [vecL2Sq, Int.natCast_add]

theorem sq_lift71_chal28_9 (v : List Int) (hv : v ∈ chalSplit 70 28 9) :
    sq 71 (lift71 v) = 64 := by
  have hlen : v.length = 70 := (chalSplit_mem_bounded 70 28 9 v hv).1
  unfold sq
  rw [sumR_succ]
  have h70 : lift71 v 70 = 0 := by simp [lift71]
  have hcongr : sumR 70 (fun i => lift71 v i * lift71 v i)
      = sumR v.length (fun i => v.getD i 0 * v.getD i 0) := by
    rw [hlen]
    apply sumR_congr; intro i hi
    simp [lift71, hi]
  rw [h70, hcongr, sumR_sq_list v (by omega), l2_sq_eq_64 v hv]
  rfl

/-- Power-basis multiplication in `Z[X] / Phi_71(X)`: cyclic convolution mod `X^71 - 1` followed by
subtracting the degree-70 coefficient `h_70` from every coordinate `0..69` (matches `Ring71Coeff::mul_schoolbook`). -/
def mulPhi71 (c u : Nat → Int) : Nat → Int :=
  fun i => conv 71 1 c u i - conv 71 1 c u 70

private theorem sumR_rev : ∀ (n : Nat) (f : Nat → Int),
    sumR n (fun i => f (n - 1 - i)) = sumR n f
  | 0, _ => rfl
  | n + 1, f => by
      have hsplit : sumR (n + 1) (fun i => f (n - i))
          = sumR 1 (fun i => f (n - i)) + sumR n (fun i => f (n - (1 + i))) := by
        have := sumR_split 1 n (fun i => f (n - i))
        rwa [Nat.add_comm 1 n] at this
      have h1 : sumR 1 (fun i => f (n - i)) = f n := by simp
      have h2 : sumR n (fun i => f (n - (1 + i))) = sumR n (fun i => f (n - 1 - i)) := by
        apply sumR_congr; intro i _; congr 1; omega
      have heq : (fun i => f (n + 1 - 1 - i)) = (fun i => f (n - i)) := by
        funext i; congr 1
      rw [heq, hsplit, h1, h2, sumR_rev n f, sumR_succ, Int.add_comm]

theorem cauchy_schwarz_sq (m : Nat) (a b : Nat → Int) :
    ip m a b * ip m a b ≤ sq m a * sq m b := by
  have hsb : 0 ≤ sq m b := sq_nonneg m b
  by_cases hb0 : sq m b = 0
  · have hip0 : ip m b a = 0 := ip_eq_zero_of_sq_nonpos m b a (by omega)
    have hcomm : ip m a b = ip m b a := by
      unfold ip; apply sumR_congr; intro i _; exact Int.mul_comm _ _
    rw [hcomm, hip0, hb0]; simp
  · have hpos : 0 < sq m b := by omega
    have hnn := sq_nonneg m (fun i => sq m b * a i + (-(ip m a b)) * b i)
    rw [sq_add, sq_smul, sq_smul] at hnn
    have hip : ip m (fun i => sq m b * a i) (fun i => -(ip m a b) * b i)
        = -(sq m b * ip m a b) * ip m a b := by
      unfold ip
      rw [← sumR_mul_left]
      apply sumR_congr; intro i _
      dsimp only
      field_alg
    rw [hip] at hnn
    have hfact : sq m b * (sq m a * sq m b) - sq m b * (ip m a b * ip m a b)
        = sq m b * sq m b * sq m a + -(ip m a b) * -(ip m a b) * sq m b
          + 2 * (-(sq m b * ip m a b) * ip m a b) := by
      field_alg
    have hmul : sq m b * (ip m a b * ip m a b) ≤ sq m b * (sq m a * sq m b) := by omega
    exact Int.le_of_mul_le_mul_left hmul hpos

theorem mulPhi71_one (u : Nat → Int) (hu70 : u 70 = 0) (i : Nat) (hi : i < 70) :
    mulPhi71 (fun k => if k = 0 then 1 else 0) u i = u i := by
  have hconv : ∀ idx, idx < 71 → conv 71 1 (fun k => if k = 0 then (1 : Int) else 0) u idx = u idx := by
    intro idx hidx
    unfold conv vsum
    have hsplit : sumR 71 (fun p => (if p = 0 then (1 : Int) else 0) * shift 71 1 p u idx)
        = sumR 1 (fun p => (if p = 0 then (1 : Int) else 0) * shift 71 1 p u idx)
          + sumR 70 (fun p => (if 1 + p = 0 then (1 : Int) else 0) * shift 71 1 (1 + p) u idx) :=
      sumR_split 1 70 (fun p => (if p = 0 then (1 : Int) else 0) * shift 71 1 p u idx)
    have htail : sumR 70 (fun p => (if 1 + p = 0 then (1 : Int) else 0) * shift 71 1 (1 + p) u idx) = 0 := by
      rw [sumR_congr 70 _ (fun _ => 0) (fun p _ => by simp), sumR_const_zero]
    rw [hsplit, htail, Int.add_zero]
    simp [shift]
  unfold mulPhi71
  rw [hconv i (by omega), hconv 70 (by omega), hu70]
  omega

/-- **Outer-commitment two-opening binding bound (`bo_sq = 4 * z_proven_sq`).** -/
theorem outer_commit_diff_bound (len : Nat) (g g' : Nat → Nat → Int) (zProvenSq : Nat)
    (hg : sqVec len 71 g ≤ (zProvenSq : Int))
    (hg' : sqVec len 71 g' ≤ (zProvenSq : Int)) :
    sqVec len 71 (fun j i => g j i - g' j i) ≤ (outerCommitSisBoundSq zProvenSq : Int) := by
  have hflat : sqVec len 71 (fun j i => g j i - g' j i)
      = sq (len * 71) (fun k => flatVec 71 g k + (-flatVec 71 g' k)) := by
    rw [← sq_flatVec 71 (by omega) len (fun j i => g j i - g' j i)]
    unfold sq flatVec
    apply sumR_congr; intro k _
    dsimp only
    have : g (k / 71) (k % 71) - g' (k / 71) (k % 71) = g (k / 71) (k % 71) + -g' (k / 71) (k % 71) := by omega
    rw [this]
  rw [hflat, sq_add, sq_neg, sq_flatVec 71 (by omega) len g, sq_flatVec 71 (by omega) len g']
  have hip := two_mul_ip_le (len * 71) 1 1 (flatVec 71 g) (fun k => -flatVec 71 g' k)
  rw [sq_neg, sq_flatVec 71 (by omega) len g, sq_flatVec 71 (by omega) len g'] at hip
  unfold outerCommitSisBoundSq
  have : ((4 * zProvenSq : Nat) : Int) = 4 * (zProvenSq : Int) := by omega
  omega

/-- Exact squared Young's inequality without rounding: `sq 71 (conv 71 1 x v) ≤ (l1 71 x)^2 * sq 71 v`. -/
private theorem young_sq_exact_71 (x v : Nat → Int) :
    sq 71 (conv 71 1 x v) ≤ l1 71 x * l1 71 x * sq 71 v := by
  have hsh_pair : ∀ (k n : Nat) (hk : k < 71) (hn : n < 71),
      2 * ip 71 (fun i => x k * shift 71 1 k v i) (fun i => x n * shift 71 1 n v i)
        ≤ 2 * (((x k).natAbs : Int) * ((x n).natAbs : Int)) * sq 71 v := by
    intro k n hk hn
    have hsh : ∀ sgn : Int, sgn = 1 ∨ sgn = -1 →
        2 * ip 71 (fun i => sgn * shift 71 1 k v i) (shift 71 1 n v) ≤ 2 * sq 71 v := by
      intro sgn hsgn
      have h := two_mul_ip_le 71 1 1 (fun i => sgn * shift 71 1 k v i) (shift 71 1 n v)
      rw [sq_smul, sq_shift 71 1 (Or.inl rfl) k hk v, sq_shift 71 1 (Or.inl rfl) n hn v] at h
      have hs1 : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> rfl
      rw [hs1] at h; omega
    have hfact : ip 71 (fun i => x k * shift 71 1 k v i) (fun i => x n * shift 71 1 n v i)
        = (x k * x n) * ip 71 (shift 71 1 k v) (shift 71 1 n v) := by
      unfold ip; rw [← sumR_mul_left]; apply sumR_congr; intro i _; dsimp only; ac_rfl
    rw [hfact]
    have habs : (x k * x n = ((x k).natAbs : Int) * ((x n).natAbs : Int)) ∨
                (x k * x n = -(((x k).natAbs : Int) * ((x n).natAbs : Int))) := by
      have h1 := Int.natAbs_mul (x k) (x n)
      rcases Int.natAbs_eq (x k * x n) with h2 | h2
      · left; rw [h2, h1, Int.natCast_mul]
      · right; rw [h2, h1, Int.natCast_mul]
    have hnn : 0 ≤ ((x k).natAbs : Int) * ((x n).natAbs : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    rcases habs with heq | heq
    · rw [heq]
      have hp := hsh 1 (Or.inl rfl)
      have h1s : ip 71 (fun i => 1 * shift 71 1 k v i) (shift 71 1 n v)
          = ip 71 (shift 71 1 k v) (shift 71 1 n v) := by
        unfold ip; apply sumR_congr; intro i _; dsimp only; rw [Int.one_mul]
      rw [h1s] at hp
      have hm := Int.mul_le_mul_of_nonneg_left hp hnn
      have e1 : ((x k).natAbs : Int) * ((x n).natAbs : Int) * (2 * ip 71 (shift 71 1 k v) (shift 71 1 n v))
          = 2 * (((x k).natAbs : Int) * ((x n).natAbs : Int) * ip 71 (shift 71 1 k v) (shift 71 1 n v)) := by ac_rfl
      have e2 : ((x k).natAbs : Int) * ((x n).natAbs : Int) * (2 * sq 71 v)
          = 2 * (((x k).natAbs : Int) * ((x n).natAbs : Int)) * sq 71 v := by ac_rfl
      omega
    · rw [heq]
      have hm := hsh (-1) (Or.inr rfl)
      have hms : ip 71 (fun i => -1 * shift 71 1 k v i) (shift 71 1 n v)
          = -(ip 71 (shift 71 1 k v) (shift 71 1 n v)) := by
        unfold ip; rw [← sumR_neg]; apply sumR_congr; intro i _; dsimp only
        rw [Int.neg_mul, Int.one_mul, Int.neg_mul]
      rw [hms] at hm
      have hmul := Int.mul_le_mul_of_nonneg_left hm hnn
      have e1 : ((x k).natAbs : Int) * ((x n).natAbs : Int) * (2 * -ip 71 (shift 71 1 k v) (shift 71 1 n v))
          = 2 * (-(((x k).natAbs : Int) * ((x n).natAbs : Int)) * ip 71 (shift 71 1 k v) (shift 71 1 n v)) := by
        rw [Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
      have e2 : ((x k).natAbs : Int) * ((x n).natAbs : Int) * (2 * sq 71 v)
          = 2 * (((x k).natAbs : Int) * ((x n).natAbs : Int)) * sq 71 v := by ac_rfl
      omega
  have hgen : ∀ n, n ≤ 71 →
      sq 71 (vsum n (fun p i => x p * shift 71 1 p v i))
        ≤ sumR n (fun p => (x p).natAbs) * sumR n (fun p => (x p).natAbs) * sq 71 v := by
    intro n
    induction n with
    | zero =>
        intro _; unfold sq vsum; simp [sumR_const_zero]
    | succ n ih =>
        intro hn
        have hs : vsum (n + 1) (fun p i => x p * shift 71 1 p v i)
            = fun i => vsum n (fun p i => x p * shift 71 1 p v i) i + x n * shift 71 1 n v i := by
          funext i; rfl
        rw [hs, sq_add, sq_smul, sq_shift 71 1 (Or.inl rfl) n (by omega) v]
        have hih := ih (by omega)
        have hip_vsum : ∀ k, k ≤ n →
            2 * ip 71 (vsum k (fun p i => x p * shift 71 1 p v i)) (fun i => x n * shift 71 1 n v i)
              ≤ 2 * (sumR k (fun p => ((x p).natAbs : Int)) * ((x n).natAbs : Int)) * sq 71 v := by
          intro k
          induction k with
          | zero =>
              intro _
              unfold ip vsum
              have h0 : sumR 71 (fun i => sumR 0 (fun j => x j * shift 71 1 j v i) * (x n * shift 71 1 n v i)) = 0 := by
                rw [sumR_congr 71 _ (fun _ => 0) (fun _ _ => by simp), sumR_const_zero]
              dsimp only
              rw [h0]; simp
          | succ k ihk =>
              intro hk
              have hsplit : ip 71 (vsum (k + 1) (fun p i => x p * shift 71 1 p v i)) (fun i => x n * shift 71 1 n v i)
                  = ip 71 (vsum k (fun p i => x p * shift 71 1 p v i)) (fun i => x n * shift 71 1 n v i)
                    + ip 71 (fun i => x k * shift 71 1 k v i) (fun i => x n * shift 71 1 n v i) := by
                unfold ip vsum
                rw [← sumR_add]
                apply sumR_congr; intro i _
                simp only [sumR_succ, Int.add_mul]
              rw [hsplit, Int.mul_add]
              have hterm := hsh_pair k n (by omega) (by omega)
              have hrest := ihk (by omega)
              rw [sumR_succ, Int.add_mul, Int.mul_add, Int.add_mul]
              omega
        have hip_le := hip_vsum n (Nat.le_refl n)
        have hxnsq : x n * x n = ((x n).natAbs : Int) * ((x n).natAbs : Int) :=
          (Int.natAbs_mul_self' (x n)).symm
        rw [sumR_succ, hxnsq]
        have hexp : (sumR n (fun p => ((x p).natAbs : Int)) + ((x n).natAbs : Int))
            * (sumR n (fun p => ((x p).natAbs : Int)) + ((x n).natAbs : Int)) * sq 71 v
            = sumR n (fun p => ((x p).natAbs : Int)) * sumR n (fun p => ((x p).natAbs : Int)) * sq 71 v
              + ((x n).natAbs : Int) * ((x n).natAbs : Int) * sq 71 v
              + 2 * (sumR n (fun p => ((x p).natAbs : Int)) * ((x n).natAbs : Int)) * sq 71 v := by
          simp only [Int.add_mul, Int.mul_add, Int.two_mul]
          have ec : ((x n).natAbs : Int) * sumR n (fun p => ((x p).natAbs : Int))
              = sumR n (fun p => ((x p).natAbs : Int)) * ((x n).natAbs : Int) := Int.mul_comm _ _
          rw [ec]; omega
        rw [hexp]; omega
  exact hgen 71 (Nat.le_refl 71)

/-- **Proven `Phi_71` power-basis operator-norm ceiling (`CHAL71_OP2_CEIL = 113`).**
For any `c` with `||c||_1 <= 46` and `||c||_2^2 <= 64` (in particular every `c in C_{28, 9}`) and
any power-basis element `u` with `u 70 = 0`, reducing `h = c * u mod (X^71 - 1)` by `Phi_71`
satisfies `||h_{0..69} - h_70 * 1||_2^2 <= 113^2 * ||u||_2^2` (`46 + 67 = 113`, since
`70 * 64 = 4480 <= 4489 = 67^2`). -/
theorem mulPhi71_sq_le_113 (c u : Nat → Int) (hc1 : l1 71 c ≤ 46) (hc2 : sq 71 c ≤ 64)
    (hu70 : u 70 = 0) :
    sq 70 (mulPhi71 c u) ≤ 113 * 113 * sq 70 u := by
  have hsu71 : sq 71 u = sq 70 u := by
    unfold sq; rw [sumR_succ, hu70]; simp
  have hSnn : 0 ≤ sq 70 u := sq_nonneg 70 u
  have hx : sq 70 (conv 71 1 c u) ≤ 46 * 46 * sq 70 u := by
    have h70le71 : sq 70 (conv 71 1 c u) ≤ sq 71 (conv 71 1 c u) := by
      have h71 : sq 71 (conv 71 1 c u) = sq 70 (conv 71 1 c u) + conv 71 1 c u 70 * conv 71 1 c u 70 := rfl
      have := mul_self_nonneg (conv 71 1 c u 70)
      omega
    have hy := young_sq_exact_71 c u
    rw [hsu71] at hy
    have hnn := l1_nonneg 71 c
    have hl1sq : l1 71 c * l1 71 c ≤ 46 * 46 := Int.mul_le_mul hc1 hc1 hnn (by omega)
    exact Int.le_trans h70le71 (Int.le_trans hy (Int.mul_le_mul_of_nonneg_right hl1sq hSnn))
  have hh70_sq : conv 71 1 c u 70 * conv 71 1 c u 70 ≤ 64 * sq 70 u := by
    have hip_eq : conv 71 1 c u 70 = ip 71 c (fun p => shift 71 1 p u 70) := rfl
    rw [hip_eq]
    have hcs := cauchy_schwarz_sq 71 c (fun p => shift 71 1 p u 70)
    have hrev : sq 71 (fun p => shift 71 1 p u 70) = sq 71 u := by
      unfold sq
      have hcongr : sumR 71 (fun p => shift 71 1 p u 70 * shift 71 1 p u 70)
          = sumR 71 (fun p => u (70 - p) * u (70 - p)) := by
        apply sumR_congr; intro p hp
        have hle : p ≤ 70 := by omega
        simp [shift, hle]
      rw [hcongr]
      exact sumR_rev 71 (fun i => u i * u i)
    rw [hrev, hsu71] at hcs
    exact Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hc2 hSnn)
  have hy_vec : sq 70 (fun _ => -(conv 71 1 c u 70)) ≤ 67 * 67 * sq 70 u := by
    have hconst : sq 70 (fun _ => -(conv 71 1 c u 70))
        = 70 * (conv 71 1 c u 70 * conv 71 1 c u 70) := by
      unfold sq
      rw [sumR_congr 70 _ (fun _ => conv 71 1 c u 70 * conv 71 1 c u 70) (fun _ _ => Int.neg_mul_neg _ _),
        sumR_const_int]
      rfl
    rw [hconst]
    have h70 : 70 * (conv 71 1 c u 70 * conv 71 1 c u 70) ≤ 70 * (64 * sq 70 u) :=
      Int.mul_le_mul_of_nonneg_left hh70_sq (by omega)
    omega
  have hadd : mulPhi71 c u = fun i => conv 71 1 c u i + -(conv 71 1 c u 70) := by
    funext i; unfold mulPhi71; omega
  rw [hadd, sq_add]
  have hip := two_mul_ip_le 70 46 67 (conv 71 1 c u) (fun _ => -(conv 71 1 c u 70))
  omega

/-- **The `Standard128` ceiling (`CHAL71_STD128_OP2_CEIL = 124`).** The same bound for the larger
challenges: for any `c` with `||c||_1 <= 52` and `||c||_2^2 <= 74` (every `c in C_{30, 11}`) and any
power-basis element `u` with `u 70 = 0`, `||h_{0..69} - h_70 * 1||_2^2 <= 124^2 * ||u||_2^2`
(`52 + 72 = 124`, since `70 * 74 = 5180 <= 5184 = 72^2`). -/
theorem mulPhi71_sq_le_124 (c u : Nat → Int) (hc1 : l1 71 c ≤ 52) (hc2 : sq 71 c ≤ 74)
    (hu70 : u 70 = 0) :
    sq 70 (mulPhi71 c u) ≤ 124 * 124 * sq 70 u := by
  have hsu71 : sq 71 u = sq 70 u := by
    unfold sq; rw [sumR_succ, hu70]; simp
  have hSnn : 0 ≤ sq 70 u := sq_nonneg 70 u
  have hx : sq 70 (conv 71 1 c u) ≤ 52 * 52 * sq 70 u := by
    have h70le71 : sq 70 (conv 71 1 c u) ≤ sq 71 (conv 71 1 c u) := by
      have h71 : sq 71 (conv 71 1 c u) = sq 70 (conv 71 1 c u) + conv 71 1 c u 70 * conv 71 1 c u 70 := rfl
      have := mul_self_nonneg (conv 71 1 c u 70)
      omega
    have hy := young_sq_exact_71 c u
    rw [hsu71] at hy
    have hnn := l1_nonneg 71 c
    have hl1sq : l1 71 c * l1 71 c ≤ 52 * 52 := Int.mul_le_mul hc1 hc1 hnn (by omega)
    exact Int.le_trans h70le71 (Int.le_trans hy (Int.mul_le_mul_of_nonneg_right hl1sq hSnn))
  have hh70_sq : conv 71 1 c u 70 * conv 71 1 c u 70 ≤ 74 * sq 70 u := by
    have hip_eq : conv 71 1 c u 70 = ip 71 c (fun p => shift 71 1 p u 70) := rfl
    rw [hip_eq]
    have hcs := cauchy_schwarz_sq 71 c (fun p => shift 71 1 p u 70)
    have hrev : sq 71 (fun p => shift 71 1 p u 70) = sq 71 u := by
      unfold sq
      have hcongr : sumR 71 (fun p => shift 71 1 p u 70 * shift 71 1 p u 70)
          = sumR 71 (fun p => u (70 - p) * u (70 - p)) := by
        apply sumR_congr; intro p hp
        have hle : p ≤ 70 := by omega
        simp [shift, hle]
      rw [hcongr]
      exact sumR_rev 71 (fun i => u i * u i)
    rw [hrev, hsu71] at hcs
    exact Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hc2 hSnn)
  have hy_vec : sq 70 (fun _ => -(conv 71 1 c u 70)) ≤ 72 * 72 * sq 70 u := by
    have hconst : sq 70 (fun _ => -(conv 71 1 c u 70))
        = 70 * (conv 71 1 c u 70 * conv 71 1 c u 70) := by
      unfold sq
      rw [sumR_congr 70 _ (fun _ => conv 71 1 c u 70 * conv 71 1 c u 70) (fun _ _ => Int.neg_mul_neg _ _),
        sumR_const_int]
      rfl
    rw [hconst]
    have h70 : 70 * (conv 71 1 c u 70 * conv 71 1 c u 70) ≤ 70 * (74 * sq 70 u) :=
      Int.mul_le_mul_of_nonneg_left hh70_sq (by omega)
    omega
  have hadd : mulPhi71 c u = fun i => conv 71 1 c u i + -(conv 71 1 c u 70) := by
    funext i; unfold mulPhi71; omega
  rw [hadd, sq_add]
  have hip := two_mul_ip_le 70 52 72 (conv 71 1 c u) (fun _ => -(conv 71 1 c u 70))
  omega

/-- **Multi-ring `OuterLab` norm-extraction inequality (`outer_lab_sis_bound_sq`) in `Z[X] / Phi_71(X)`.**
Measures power-basis residuals `z - sum_b mulPhi71 (c_b) (u_b)` over `sqVec bw 70` using the
proven `Phi_71` operator-norm ceiling `CHAL71_OP2_CEIL = 113` (`mulPhi71_sq_le_113`). -/
theorem multi_ring_outer_lab_sis_bound
    (bw arity zProvenSq inBoundSq : Nat) (harity : 2 ≤ arity)
    (z : Nat → Nat → Int) (u : Nat → Nat → Nat → Int)
    (chals : Nat → List Int)
    (hchals : ∀ b, 1 ≤ b → b < arity → chals b ∈ chalSplit 70 28 9)
    (hu70 : ∀ b, b < arity → ∀ j, j < bw → u b j 70 = 0)
    (hz : sqVec bw 70 z ≤ (zProvenSq : Int))
    (hu : sumR arity (fun b => sqVec bw 70 (u b)) ≤ (jlProvenSq inBoundSq : Int)) :
    let cLift : Nat → Nat → Int := fun b =>
      if b = 0 then (fun i => if i = 0 then 1 else 0) else lift71 (chals b)
    sqVec bw 70 (fun j i => z j i - sumR arity (fun b => mulPhi71 (cLift b) (u b j) i))
      ≤ (outerLabSisBoundSq zProvenSq inBoundSq arity : Int) := by
  intro cLift
  let L : Nat → Int := fun b => if b = 0 then 1 else 113
  have hblock : ∀ b, b < arity →
      sqVec bw 70 (fun j => mulPhi71 (cLift b) (u b j)) ≤ (L b * L b) * sqVec bw 70 (u b) := by
    intro b hb
    unfold sqVec
    rw [← sumR_mul_left]
    apply sumR_le
    intro j hj
    by_cases h0 : b = 0
    · subst h0
      have hcongr : sq 70 (mulPhi71 (cLift 0) (u 0 j)) = sq 70 (u 0 j) := by
        unfold sq
        apply sumR_congr; intro i hi
        have h1 := mulPhi71_one (u 0 j) (hu70 0 hb j hj) i hi
        simp only [cLift, ↓reduceIte]
        rw [h1]
      rw [hcongr]
      simp [L]
    · simp only [cLift, L, h0, ↓reduceIte]
      have hmem := hchals b (by omega) hb
      have hc1 : l1 71 (lift71 (chals b)) ≤ 46 := by
        rw [l1_lift71_chal28_9 (chals b) hmem]; exact Int.le_refl 46
      have hc2 : sq 71 (lift71 (chals b)) ≤ 64 := by
        rw [sq_lift71_chal28_9 (chals b) hmem]; exact Int.le_refl 64
      exact mulPhi71_sq_le_113 (lift71 (chals b)) (u b j) hc1 hc2 (hu70 b hb j hj)
  have hcs_vec : ∀ (m : Nat) (w : Nat → Nat → Int) (V : Nat → Int),
      (∀ b, b < arity → 0 < L b) →
      (∀ b, b < arity → 0 ≤ V b) →
      (∀ b, b < arity → sq m (w b) ≤ L b * L b * V b) →
      sq m (vsum arity w) ≤ sumR arity (fun b => L b * L b) * sumR arity V := by
    intro m w V hLpos hV0 hw
    have hind : ∀ k, k ≤ arity →
        sq m (vsum k w) ≤ sumR k (fun b => L b * L b) * sumR k V := by
      intro k
      induction k with
      | zero =>
          intro _; unfold sq vsum; simp [sumR_const_zero]
      | succ k ih =>
          intro hk
          by_cases hk0 : k = 0
          · subst hk0
            have hv1 : vsum 1 w = w 0 := by funext i; simp [vsum]
            rw [hv1]
            simpa using hw 0 (by omega)
          · have hApos : 0 < sumR k (fun b => L b * L b) := by
              have h0 := hLpos 0 (by omega)
              have h0sq : 0 < L 0 * L 0 := Int.mul_pos h0 h0
              have hle := term_le_sumR k (fun b => L b * L b) (fun b _ => mul_self_nonneg (L b)) 0 (by omega)
              omega
            have hBpos : 0 < L k * L k := Int.mul_pos (hLpos k (by omega)) (hLpos k (by omega))
            let A := sumR k (fun b => L b * L b)
            let B := L k * L k
            have hABpos : 0 < A * B := Int.mul_pos hApos hBpos
            have hX : sq m (vsum k w) ≤ A * sumR k V := ih (by omega)
            have hY : sq m (w k) ≤ B * V k := hw k (by omega)
            have hkey := two_mul_ip_le m A B (vsum k w) (w k)
            have hs : vsum (k + 1) w = fun i => vsum k w i + w k i := by funext i; rfl
            rw [hs, sq_add]
            have hmul : A * B * (sq m (vsum k w) + sq m (w k) + 2 * ip m (vsum k w) (w k))
                ≤ A * B * ((A + B) * (sumR k V + V k)) := by
              have hstep1 : A * B * (2 * ip m (vsum k w) (w k))
                  ≤ B * B * sq m (vsum k w) + A * A * sq m (w k) := by
                have : A * B * (2 * ip m (vsum k w) (w k)) = 2 * (A * B) * ip m (vsum k w) (w k) := by ac_rfl
                omega
              have hBB : 0 ≤ B * B := mul_self_nonneg B
              have hAA : 0 ≤ A * A := mul_self_nonneg A
              have hstep2 : (A * B + B * B) * sq m (vsum k w) ≤ (A * B + B * B) * (A * sumR k V) :=
                Int.mul_le_mul_of_nonneg_left hX (by omega)
              have hstep3 : (A * B + A * A) * sq m (w k) ≤ (A * B + A * A) * (B * V k) :=
                Int.mul_le_mul_of_nonneg_left hY (by omega)
              have eL : A * B * (sq m (vsum k w) + sq m (w k) + 2 * ip m (vsum k w) (w k))
                  = A * B * sq m (vsum k w) + A * B * sq m (w k) + A * B * (2 * ip m (vsum k w) (w k)) := by
                field_alg
              have eM : (A * B + B * B) * sq m (vsum k w) + (A * B + A * A) * sq m (w k)
                  = A * B * sq m (vsum k w) + A * B * sq m (w k) + (B * B * sq m (vsum k w) + A * A * sq m (w k)) := by
                field_alg
              have eR : (A * B + B * B) * (A * sumR k V) + (A * B + A * A) * (B * V k)
                  = A * B * ((A + B) * (sumR k V + V k)) := by
                field_alg
              omega
            rw [sumR_succ, sumR_succ]
            exact Int.le_of_mul_le_mul_left hmul hABpos
    exact hind arity (Nat.le_refl arity)
  have hfold_sq : sq (bw * 70) (vsum arity (fun b => flatVec 70 (fun j => mulPhi71 (cLift b) (u b j))))
      ≤ ((1 + (arity - 1) * (113 * 113) : Nat) : Int) * (jlProvenSq inBoundSq : Int) := by
    have hcs := hcs_vec (bw * 70)
      (fun b => flatVec 70 (fun j => mulPhi71 (cLift b) (u b j)))
      (fun b => sqVec bw 70 (u b))
      (fun b _ => by by_cases h0 : b = 0 <;> simp [L, h0])
      (fun b _ => sqVec_nonneg bw 70 (u b))
      (fun b hb => by
        rw [sq_flatVec 70 (by omega) bw]
        exact hblock b hb)
    have hLsum : sumR arity (fun b => L b * L b) = ((1 + (arity - 1) * (113 * 113) : Nat) : Int) := by
      have hsplit : ∀ k, 1 ≤ k → sumR k (fun b => L b * L b) = 1 + ((k - 1 : Nat) : Int) * (113 * 113) := by
        intro k
        induction k with
        | zero => intro h; omega
        | succ k ih =>
            intro _
            by_cases hk0 : k = 0
            · subst hk0; simp [L]
            · rw [sumR_succ, ih (by omega)]
              have hkL : L k = 113 := by simp [L, hk0]
              rw [hkL]
              have : ((k : Nat) : Int) = ((k - 1 : Nat) : Int) + 1 := by omega
              rw [Nat.add_sub_cancel, this, Int.add_mul, Int.one_mul]
              omega
      rw [hsplit arity (by omega)]
      omega
    rw [hLsum] at hcs
    exact Int.le_trans hcs (Int.mul_le_mul_of_nonneg_left hu (by omega))
  have hres_flat : sqVec bw 70 (fun j i => z j i - sumR arity (fun b => mulPhi71 (cLift b) (u b j) i))
      = sq (bw * 70) (fun k => flatVec 70 z k + -(vsum arity (fun b => flatVec 70 (fun j => mulPhi71 (cLift b) (u b j))) k)) := by
    rw [← sq_flatVec 70 (by omega) bw]
    unfold sq flatVec vsum
    apply sumR_congr; intro k _
    dsimp only
    have : z (k / 70) (k % 70) - sumR arity (fun b => mulPhi71 (cLift b) (u b (k / 70)) (k % 70))
        = z (k / 70) (k % 70) + -sumR arity (fun b => mulPhi71 (cLift b) (u b (k / 70)) (k % 70)) := by omega
    rw [this]
  rw [hres_flat]
  let bZ : Nat := ceilSqrt zProvenSq
  let bFold : Nat := ceilSqrt ((1 + (arity - 1) * (113 * 113)) * jlProvenSq inBoundSq)
  have hzB : sq (bw * 70) (flatVec 70 z) ≤ (bZ : Int) * (bZ : Int) := by
    rw [sq_flatVec 70 (by omega) bw z]
    have hle := le_ceilSqrt_sq zProvenSq
    have : (zProvenSq : Int) ≤ (bZ : Int) * (bZ : Int) := by exact_mod_cast hle
    exact Int.le_trans hz this
  have hfB : sq (bw * 70) (fun k => -(vsum arity (fun b => flatVec 70 (fun j => mulPhi71 (cLift b) (u b j))) k))
      ≤ (bFold : Int) * (bFold : Int) := by
    rw [sq_neg]
    have hle := le_ceilSqrt_sq ((1 + (arity - 1) * (113 * 113)) * jlProvenSq inBoundSq)
    have hcast : ((1 + (arity - 1) * (113 * 113) : Nat) : Int) * (jlProvenSq inBoundSq : Int)
        ≤ (bFold : Int) * (bFold : Int) := by
      have : (((1 + (arity - 1) * (113 * 113)) * jlProvenSq inBoundSq : Nat) : Int) ≤ (bFold : Int) * (bFold : Int) := by
        exact_mod_cast hle
      simpa [Int.natCast_mul] using this
    exact Int.le_trans hfold_sq hcast
  have hm := minkowski (bw * 70) (bZ : Int) (bFold : Int) _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _) hzB hfB
  unfold outerLabSisBoundSq
  have heq : ((bZ + bFold) * (bZ + bFold) : Nat) = ((bZ : Int) + (bFold : Int)) * ((bZ : Int) + (bFold : Int)) := by
    simp [Int.natCast_mul, Int.natCast_add]
  simpa only [← heq] using hm

end GeometryAndNorm

/-! ## 6. Concrete Deployed `OuterLabPlan` Schedules (`nv = 16, 20, 24`) Checked as Inputs -/

section DeployedSchedules

/-- Exact Lean mirror of `ring71.rs::ceil_log2_x8` (`ring71.rs:906-936`), structurally recursive
so kernel evaluation completes in milliseconds with zero `WellFounded.fix`. -/
def pow30_8 : List Nat :=
  [1_073_741_824, 1_170_935_903, 1_276_926_165, 1_392_512_008,
   1_518_500_249, 1_655_950_055, 1_805_841_522, 1_969_301_135, 2_147_483_648]

def log2Bin : Nat → Nat → Nat → Nat → Nat
  | 0, lo, _, _ => lo
  | fuel + 1, lo, hi, x =>
      let mid := (lo + hi) / 2
      if 2 ^ mid ≤ x then log2Bin fuel mid hi x
      else log2Bin fuel lo mid x

def ceilLog2X8 (x : Nat) : Nat :=
  if x ≤ 1 then 0
  else
    let e := log2Bin 7 0 128 x
    let scaled :=
      if e ≤ 30 then x * 2 ^ (30 - e)
      else
        let sh := e - 30
        let d := 2 ^ sh
        (x + d - 1) / d
    let f := (List.range 8).foldl (fun acc idx => if acc = idx && pow30_8.getD idx 0 < scaled then idx + 1 else acc) 0
    e * 8 + f

/-- Exact `ring71.rs::geometry_scaled_71`. -/
def geometryScaled71 (betaSq : Nat) : Nat :=
  (betaSq * 10_629 + 9_999) / 10_000

/-- Exact `Everyday80` (`delta_0 <= 1.0045`, BKZ `beta ~ 335`, ~86 bits quantum / ~98 bits classical
Core-SVP) Module-SIS rank check matching `ring71.rs::sis_rank_ring71_for_tier` at that tier. -/
def sisRankOk71Exact (betaSq kappa : Nat) : Bool :=
  let geoSq := max 1 (geometryScaled71 betaSq)
  let lb8 := ceilLog2X8 geoSq
  sisRankOk71Everyday80 lb8 kappa

/-- Deployed per-round specification matching `outer_lab.rs::OuterRoundPlan`. -/
structure OuterRoundSpec where
  nIn : Nat
  arity : Nat
  bw : Nat
  rankA : Nat
  commitT : Bool
  commitH : Bool
  rankO : Nat
  digitBits : Nat
  digits : Nat
  inBoundSq : Nat
  outBoundSq : Nat
  betaASq : Nat
  betaOSq : Nat
  deriving Repr, DecidableEq

def OuterRoundSpec.numH (rp : OuterRoundSpec) : Nat :=
  rp.arity * (rp.arity + 1) / 2 - 1

def OuterRoundSpec.lenT (rp : OuterRoundSpec) : Nat :=
  if rp.commitT then rp.arity * rp.rankA * rp.digits else 0

def OuterRoundSpec.lenH (rp : OuterRoundSpec) : Nat :=
  if rp.commitH then rp.numH * rp.digits else 0

def OuterRoundSpec.nOut (rp : OuterRoundSpec) : Nat :=
  rp.bw + rp.lenT + rp.lenH

structure OuterLabPlanSpec where
  n0 : Nat
  inBoundSq : Nat
  rounds : List OuterRoundSpec
  deriving Repr, DecidableEq

def maxBetaSq71 : Nat := (p61 / 2) * (p61 / 2)

/-- Verify a single round of an `OuterLabPlanSpec`. -/
def checkRoundSpec (rp : OuterRoundSpec) (isLast : Bool) : Bool :=
  let zProvenSq := if isLast then rp.outBoundSq else jlProvenSq rp.outBoundSq
  let expBetaA := outerLabSisBoundSq zProvenSq rp.inBoundSq rp.arity
  let expBetaO := if rp.commitT || rp.commitH then outerCommitSisBoundSq zProvenSq else 0
  decide (2 ≤ rp.arity) &&
  decide (rp.bw = (rp.nIn + rp.arity - 1) / rp.arity) &&
  (!isLast || (!rp.commitT && !rp.commitH)) &&
  decide (rp.betaASq = expBetaA) &&
  decide (rp.betaOSq = expBetaO) &&
  decide (rp.betaASq < maxBetaSq71) &&
  sisRankOk71Exact rp.betaASq rp.rankA &&
  (if rp.commitT || rp.commitH then
      decide (0 < rp.digits) && decide (rp.betaOSq < maxBetaSq71) && sisRankOk71Exact rp.betaOSq rp.rankO
   else decide (rp.rankO = 0))

/-- Verify round-to-round chaining and every round's extraction & Module-SIS bounds. -/
def checkRoundsChain : Nat → Nat → List OuterRoundSpec → Bool
  | _, _, [] => false
  | curN, curIn, [rp] =>
      decide (rp.nIn = curN) && decide (rp.inBoundSq = curIn) && checkRoundSpec rp true
  | curN, curIn, rp :: rest =>
      decide (rp.nIn = curN) && decide (rp.inBoundSq = curIn) &&
        checkRoundSpec rp false && checkRoundsChain rp.nOut rp.outBoundSq rest

def planSoundnessCheck (plan : OuterLabPlanSpec) : Bool :=
  checkRoundsChain plan.n0 plan.inBoundSq plan.rounds

/-- Soundness of `planSoundnessCheck`. -/
theorem planSoundnessCheck_implies_all_rounds_ok (plan : OuterLabPlanSpec)
    (h : planSoundnessCheck plan = true) :
    ∀ rp ∈ plan.rounds,
      2 ≤ rp.arity ∧
      rp.betaASq < maxBetaSq71 ∧
      sisRankOk71Exact rp.betaASq rp.rankA = true ∧
      ((rp.commitT || rp.commitH) = true →
        rp.betaOSq < maxBetaSq71 ∧ sisRankOk71Exact rp.betaOSq rp.rankO = true) := by
  have haux : ∀ (curN curIn : Nat) (rs : List OuterRoundSpec),
      checkRoundsChain curN curIn rs = true →
      ∀ rp ∈ rs,
        2 ≤ rp.arity ∧ rp.betaASq < maxBetaSq71 ∧ sisRankOk71Exact rp.betaASq rp.rankA = true ∧
        ((rp.commitT || rp.commitH) = true →
          rp.betaOSq < maxBetaSq71 ∧ sisRankOk71Exact rp.betaOSq rp.rankO = true) := by
    intro curN curIn rs
    induction rs generalizing curN curIn with
    | nil => intro h0; simp [checkRoundsChain] at h0
    | cons r rest ih =>
        cases rest with
        | nil =>
            intro h0 rp hrp
            simp only [List.mem_singleton] at hrp; subst hrp
            simp only [checkRoundsChain, checkRoundSpec, Bool.and_eq_true, decide_eq_true_eq] at h0
            refine ⟨h0.2.1.1.1.1.1.1.1, h0.2.1.1.2, h0.2.1.2, fun hco => ?_⟩
            have houter := h0.2.2
            simp only [hco, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at houter
            exact ⟨houter.1.2, houter.2⟩
        | cons r2 rest2 =>
            intro h0 rp hrp
            simp only [checkRoundsChain, Bool.and_eq_true, decide_eq_true_eq] at h0
            rcases List.mem_cons.mp hrp with rfl | hrest
            · have hr := h0.1.2
              simp only [checkRoundSpec, Bool.and_eq_true, decide_eq_true_eq] at hr
              refine ⟨hr.1.1.1.1.1.1.1, hr.1.1.2, hr.1.2, fun hco => ?_⟩
              have houter := hr.2
              simp only [hco, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at houter
              exact ⟨houter.1.2, houter.2⟩
            · exact ih r.nOut r.outBoundSq h0.2 rp hrest
  exact haux plan.n0 plan.inBoundSq plan.rounds h

/-! ### Exact LEASH-safe deployed schedules emitted by `OuterLabPlan::build` for `nv = 16, 20, 24` -/

def deployedPlan_norm1_nv16 : OuterLabPlanSpec :=
  ⟨666, 191928320, [
    ⟨666, 4, 167, 5, false, false, 0, 0, 0, 191928320, 41456517120, 66007386507049, 0⟩
  ]⟩

def deployedPlan_norm1_nv20 : OuterLabPlanSpec :=
  ⟨2629, 376910400, [
    ⟨2629, 6, 439, 6, true, true, 4, 11, 6, 376910400, 111014599680, 234190286938729, 3789298335744⟩,
    ⟨775, 4, 194, 7, true, false, 6, 16, 4, 111014599680, 30325127004160, 42677816713210000, 1035097668408664⟩,
    ⟨306, 3, 102, 9, false, false, 0, 0, 0, 30325127004160, 5822424384798720, 7006985964340152025, 0⟩
  ]⟩

def deployedPlan_norm1_nv24 : OuterLabPlanSpec :=
  ⟨11542, 3961359680, [
    ⟨11542, 12, 962, 7, true, true, 5, 11, 6, 3961359680, 1009825121280, 5161219513690384, 34468697473024⟩,
    ⟨1928, 6, 322, 8, true, true, 7, 16, 4, 1009825121280, 257769678970880, 621946966045916449, 8798538375539372⟩,
    ⟨594, 3, 198, 10, true, false, 9, 21, 3, 257769678970880, 54251792050421760, 66838792712189212521, 1851794501987729408⟩,
    ⟨288, 3, 96, 13, false, false, 0, 0, 0, 54251792050421760, 10416344073680977920, 12535530188572376349849, 0⟩
  ]⟩

def deployedPlan_fp_nv16 : OuterLabPlanSpec :=
  ⟨1223, 131463143653376, [
    ⟨1223, 4, 306, 10, true, false, 9, 21, 3, 131463143653376, 34742723946479616, 50409942518416386304, 1185884977373170896⟩,
    ⟨426, 3, 142, 13, false, false, 0, 0, 0, 34742723946479616, 6670602997724086272, 8027724954527531218564, 0⟩
  ]⟩

def deployedPlan_fp_nv20 : OuterLabPlanSpec :=
  ⟨5128, 1805491813482496, [
    ⟨5128, 8, 641, 12, true, true, 10, 16, 4, 1805491813482496, 433347725325977600, 1523548200924317336041, 14791602357793368748⟩,
    ⟨1165, 4, 292, 14, true, false, 12, 21, 3, 433347725325977600, 93611994029295452160, 163733384431385777184400, 3195289396199951433728⟩,
    ⟨460, 3, 154, 17, false, false, 0, 0, 0, 93611994029295452160, 17973502853624726814720, 21630179074374081079373376, 0⟩
  ]⟩

def deployedPlan_fp_nv24 : OuterLabPlanSpec :=
  ⟨28937, 27268860619390976, [
    ⟨28937, 16, 1809, 13, true, true, 11, 16, 4, 27268860619390976, 6544604286828881920, 47780539761662835324961, 223389159657092502872⟩,
    ⟨3181, 6, 531, 16, true, true, 13, 16, 4, 6544604286828881920, 1570705055129393192960, 4016254002461875835664784, 53613399215083287653036⟩,
    ⟨995, 4, 249, 18, true, false, 16, 21, 3, 1570705055129393192960, 339272303331981780910080, 593461405532292110180535169, 11580494620398311455064064⟩,
    ⟨465, 3, 155, 21, false, false, 0, 0, 0, 339272303331981780910080, 65140282239740501934735360, 78392953297704675345873997284, 0⟩
  ]⟩

/-- **All six real deployed `OuterLabPlan` schedules (`nv = 16, 20, 24`, both `norm1_mask1280`
and `generalfp`) pass full round chaining, exact norm-extraction, no-wraparound, and `Everyday80`
(`delta_0 <= 1.0045`, ~86 bits quantum / ~98 bits classical Core-SVP) Module-SIS verification in
the Lean kernel.** -/
theorem deployed_plans_nv_16_20_24_verified :
    planSoundnessCheck deployedPlan_norm1_nv16 = true ∧
    planSoundnessCheck deployedPlan_norm1_nv20 = true ∧
    planSoundnessCheck deployedPlan_norm1_nv24 = true ∧
    planSoundnessCheck deployedPlan_fp_nv16 = true ∧
    planSoundnessCheck deployedPlan_fp_nv20 = true ∧
    planSoundnessCheck deployedPlan_fp_nv24 = true := by
  decide +kernel

/-! ### Descriptive falsifiers -/

/-- **Falsifier (`forged_cross_term_fails_folded_lane`)**: over `Fp61`, forging a cross term `h_{0,1}`
makes the folded linear residual strictly nonzero at `c_1 = 2`. -/
theorem forged_cross_term_fails_folded_lane :
    let l0 : List Fp61 := [one]
    let l1 : List Fp61 := [one]
    let u0 : List Fp61 := [one]
    let u1 : List Fp61 := [one]
    let rhs : Fp61 := Fp61.ofNat 2
    let forgedH : List Fp61 := [one, Fp61.ofNat 3]
    let c1 : Fp61 := Fp61.ofNat 2
    rdot (foldBlocks [l0, l1] [c1]) (foldBlocks [u0, u1] [c1]) ≠ evalFoldedRhs rhs forgedH [c1] := by
  decide

/-- **Falsifier (`nonzero_mean_lift_strictly_larger_than_trace_zero_projection`)**: for the
all-ones vector `v = (1, ..., 1)`, `||v||_2^2 = 71`, whereas its trace-zero projection is `0`. -/
theorem nonzero_mean_lift_strictly_larger_than_trace_zero_projection :
    let v : Nat → Int := fun _ => 1
    sq 71 (fun i => 71 * v i - sumR 71 v) = 0 ∧ sq 71 v = 71 := by
  decide +kernel

/-- **Falsifier (`insufficient_sis_rank_rejected_by_plan_check`)**: lowering `rank_a` by 1 on
`deployedPlan_norm1_nv20`'s final round (`9 -> 8`) fails `planSoundnessCheck`. -/
theorem insufficient_sis_rank_rejected_by_plan_check :
    let badPlan : OuterLabPlanSpec := ⟨2629, 376910400, [
      ⟨2629, 6, 439, 6, true, true, 4, 11, 6, 376910400, 111014599680, 234190286938729, 3789298335744⟩,
      ⟨775, 4, 194, 7, true, false, 6, 16, 4, 111014599680, 30325127004160, 42677816713210000, 1035097668408664⟩,
      ⟨306, 3, 102, 8, false, false, 0, 0, 0, 30325127004160, 5822424384798720, 7006985964340152025, 0⟩
    ]⟩
    planSoundnessCheck badPlan = false := by
  decide +kernel

end DeployedSchedules

end Dsig.Crypto.OuterLabSound
