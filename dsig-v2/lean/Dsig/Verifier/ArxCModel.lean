import Dsig.Verifier.ArxCRun

/-! # The compiled `ArxCo` receiver's outer phase is `ArxSkipSound.skipZerocheck`

`Dsig.Verifier.ArxC.receive`, the receiver `ArxCo::verify_in` runs (compiled to C by
`lean-c-link`), at the model instance of `Dsig.Verifier.ArxCSound` (a field `F`, a prover
strategy `P pref n`, the challenges `ch`):

* `words_facts`, `wordsOk_sound`: what the compiled `ArxC.wordsOk` gives. One to 64 parts, the row
  variables `V < 104`, each part's `v_m = kv - 1 + l_m - hv` at most `V` (largest first); the
  width is 32 or 64 and the words decode (`decode`, every tag `0 .. 10`) to a well-formed
  `Arx.Prog` with the counts they state. `Wd w` reads the words alone.
* `outer_eq`: `ArxC.outer` as the list it appends, the counters it moves and its verdict, the
  check `outerVal = 0`; `receive_ok`: the positions phase only conjoins one more check.
* `outerVal_eq`, `outer_model`: over `E`, the outer phase accepts exactly when
  `skipZerocheck pins V vs` runs to `outOf` against `stratOf`, the prover's messages as the strategy the
  reduction takes (the row rounds in coefficient form, `coeffStrategy`).
* `receive_sound`: `skipZerocheck_count` with its acceptance replaced by "`ArxC.receive`
  accepts": a statement about the definition that runs. Its remaining hypotheses are the kernel
  contract of `ax_skip_pt`, `ax_pin_pt` and `ax_node` (`arx::lean::tests::
  the_kernels_return_the_lean_constants`), the challenge set, and the case counted.

Not here: what the positions phase reduces the finals to (its check is conjoined and not yet
given a meaning), and that `runSum`/`cstSum` compute the transposed slot weight.
-/

namespace Dsig.Verifier.ArxCModel

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.ArxCSound Dsig.Verifier.ArxCRun
open Dsig.Verifier.ArxCLag (getD_cur getD_old lagList lagList_length lagList_pw pre_congr)

set_option autoImplicit false

/-! ## What `wordsOk` gives -/

theorem foldl_and {α : Type} (g : α → Bool) : ∀ (l : List α) (b : Bool),
    l.foldl (fun a k => a && g k) b = (b && l.all g)
  | [], b => by simp
  | x :: l, b => by rw [List.foldl_cons, foldl_and g l, List.all_cons, Bool.and_assoc]

/-- A compiled `allW` that holds holds at every index below its bound. -/
theorem allW_true (n : UInt64) (f : UInt64 → Bool) (h : ArxC.allW n f = true) :
    ∀ i, i < n.toNat → f (UInt64.ofNat i) = true := by
  unfold ArxC.allW at h
  rw [loop_eq, foldl_and (fun k => f (UInt64.ofNat k)), Bool.true_and, List.all_eq_true] at h
  exact fun i hi => h i (List.mem_range.2 hi)

theorem clog2_le (x : UInt64) : (ArxC.clog2 x).toNat ≤ 64 := by
  unfold ArxC.clog2
  split
  · simp
  · rename_i hx
    have hx' : 1 < x.toNat := by
      have := mt UInt64.le_iff_toNat_le.2 hx; simp at this; omega
    have hl : (UInt64.log2 (x - 1)).toNat < 64 := by
      show Nat.log2 (x - 1).toNat < 64
      exact (Nat.log2_lt (by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp; omega)).2
        (x - 1).toNat_lt
    rw [u_add (by rw [show (1 : UInt64).toNat = 1 from rfl]; omega), show (1 : UInt64).toNat = 1 from rfl]
    omega

/-- The statement's words alone as an instance of the operations, with no field: the
quantities `ArxC` reads from the words (`rowVars`, `parts`, `wordsOk`, …) at the model are these. -/
def Wd (_ : UInt64 → UInt64) : Type := Unit

instance wordsOps (w : UInt64 → UInt64) : ArxC.Ops (Wd w) Unit where
  mul _ _ := ()
  add _ _ := ()
  sub _ _ := ()
  zero := ()
  one := ()
  inv _ := ()
  node _ := ()
  skipPt _ := ()
  pinPt _ := ()
  eqIdx _ _ _ _ := ()
  word := w
  push _ _ := ()
  get _ _ := ()
  len _ := 0
  recv _ _ _ := ()
  draw _ := ()
  assertZero _ _ := ()
  eqPush _ _ _ := ()
  dot _ _ _ _ := ()
  vadd _ _ _ _ _ := ()
  msum _ _ _ _ := ()

/-- The row variables `V` of the zerocheck, as a number. -/
def nV (w : UInt64 → UInt64) : Nat := (ArxC.rowVars (H := Wd w)).toNat

/-- The parts `M`, as a number. -/
def nM (w : UInt64 → UInt64) : Nat := (ArxC.parts (Wd w)).toNat

/-- Part `m`'s row variables `v_m = kv - 1 + l_m - hv`, as the receiver computes them. -/
def vmOf (w : UInt64 → UInt64) (m : Nat) : Nat :=
  (ArxC.kvOf (Wd w) - 1 + ArxC.lpOf (Wd w) (UInt64.ofNat m) - ArxC.hvOf (Wd w)).toNat

/-- The parts' row variables, largest first: the `vs` of `ArxSkipSound.skipZerocheck`. -/
def vsOf (w : UInt64 → UInt64) : List Nat := (List.range (nM w)).map (vmOf w)

/-- **What `wordsOk` gives the receiver.** One to 64 parts; `V < 104`; every part's row
variables at most `V`, the first exactly `V`. -/
theorem words_facts (w : UInt64 → UInt64) (hok : ArxC.wordsOk (Wd w) = true) :
    1 ≤ nM w ∧ nM w ≤ 64 ∧ nV w < 104 ∧ (∀ m, m < nM w → vmOf w m ≤ nV w) ∧ vmOf w 0 = nV w := by
  simp only [ArxC.wordsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨_, _, _, _, _, hM1, hM64, _, _, hkv, _, _, _, _, _, _, hlp⟩ := hok
  have hlp' := allW_true _ _ hlp
  have hkv1 : 1 ≤ (ArxC.kvOf (Wd w)).toNat ∧ (ArxC.kvOf (Wd w)).toNat ≤ 64 := by
    rw [hkv]; unfold ArxC.maxW
    have := clog2_le (ArxC.nAdv (Wd w) + ArxC.nOut (Wd w))
    split
    · rename_i h; have := UInt64.lt_iff_toNat_lt.1 h; simp at this; omega
    · simp
  have hhv : (ArxC.hvOf (Wd w)).toNat ≤ 1 := by unfold ArxC.hvOf; split <;> simp
  have hM1' : 1 ≤ (ArxC.parts (Wd w)).toNat := by simpa using UInt64.le_iff_toNat_le.1 hM1
  have hM64' : (ArxC.parts (Wd w)).toNat ≤ 64 := by simpa using UInt64.le_iff_toNat_le.1 hM64
  have hent : ∀ i, i < (ArxC.parts (Wd w)).toNat →
      (ArxC.hvOf (Wd w)).toNat ≤ (ArxC.lpOf (Wd w) (UInt64.ofNat i)).toNat ∧
        (ArxC.lpOf (Wd w) (UInt64.ofNat i)).toNat ≤ 40 ∧
        (i = 0 ∨ (ArxC.lpOf (Wd w) (UInt64.ofNat i)).toNat < (ArxC.lpOf (Wd w) (UInt64.ofNat (i - 1))).toNat) := by
    intro i hi
    have h := hlp' i hi
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨UInt64.le_iff_toNat_le.1 h1, by simpa using UInt64.le_iff_toNat_le.1 h2, ?_⟩
    by_cases hi0 : i = 0
    · exact Or.inl hi0
    · rcases h3 with h3 | h3
      · left
        have := congrArg UInt64.toNat h3
        rwa [u_ofNat (by omega)] at this
      · right
        have h' := UInt64.lt_iff_toNat_lt.1 h3
        rwa [show UInt64.ofNat i - 1 = UInt64.ofNat (i - 1) by
          apply UInt64.toNat_inj.1
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [u_ofNat (by omega)]; simp; omega)),
            u_ofNat (by omega), u_ofNat (by omega)]; simp] at h'
  have hdec : ∀ i, i < (ArxC.parts (Wd w)).toNat →
      (ArxC.lpOf (Wd w) (UInt64.ofNat i)).toNat ≤ (ArxC.lpOf (Wd w) (UInt64.ofNat 0)).toNat := by
    intro i
    induction i with
    | zero => intro _; exact Nat.le_refl _
    | succ i ih =>
      intro hi
      have h := (hent (i + 1) hi).2.2
      simp only [Nat.add_sub_cancel] at h
      rcases h with h | h
      · omega
      · exact Nat.le_trans (Nat.le_of_lt h) (ih (by omega))
  have hvm : ∀ i, i < (ArxC.parts (Wd w)).toNat → vmOf w i =
      (ArxC.kvOf (Wd w)).toNat - 1 + (ArxC.lpOf (Wd w) (UInt64.ofNat i)).toNat - (ArxC.hvOf (Wd w)).toNat := by
    intro i hi
    have he := hent i hi
    have hk1 : (ArxC.kvOf (Wd w) - 1).toNat = (ArxC.kvOf (Wd w)).toNat - 1 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))
    have hsum : (ArxC.kvOf (Wd w) - 1 + ArxC.lpOf (Wd w) (UInt64.ofNat i)).toNat =
        (ArxC.kvOf (Wd w)).toNat - 1 + (ArxC.lpOf (Wd w) (UInt64.ofNat i)).toNat := by
      rw [u_add (by rw [hk1]; omega), hk1]
    unfold vmOf
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hsum]; omega)), hsum]
  have hV : nV w = vmOf w 0 := rfl
  have h0 := hent 0 (by omega)
  refine ⟨hM1', hM64', ?_, fun m hm => ?_, hV.symm⟩
  · rw [hV, hvm 0 (by omega)]; omega
  · rw [hV, hvm 0 (by omega), hvm m hm]
    have := hdec m hm
    have := (hent m hm).1
    omega

/-- The model reads the statement's words as `Wd` does. -/
theorem wordsOk_model {F : Type} [LawfulField F] (env : Env F) :
    ArxC.wordsOk (Model env) = ArxC.wordsOk (Wd env.w) := rfl


/-! ## The outer phase as a list -/

section outer

variable {F : Type} [LawfulField F] {env : Env F}

variable (env) in
/-- `Q(λ)` as the receiver forms it: `Σ_{i<128} sent_i pw_i(λ)`, the skip message received
after `V - d + 1` challenges and `λ` the next one. -/
noncomputable def qlamF (V d : Nat) : F :=
  sumTo (fun i => mul ((msgK env 128 (V - d + 1) 0).getD i zero) (pwOf env (chAt env (V - d + 1)) i)) 128

variable (env) in
/-- `τ`: the `d` pinned coordinates, then `V - d` challenges. -/
def tauL (V d : Nat) : List F := (List.range d).map env.pinPt ++ (List.range (V - d)).map (chAt env)

variable (env) in
/-- The row point: the row rounds' challenges. -/
def ptsL (V d : Nat) : List F := (List.range V).map fun j => chAt env (V - d + 2 + j)

variable (env) in
/-- The parts' finals `(fa_m, fb_m, fc_m)`, received after every row round. -/
def finL (V d M : Nat) : List F := (List.range M).flatMap (msg3 env (V - d + 2 + V) (1 + V))

variable (env) in
/-- Part `m`'s final `i` (`0`: `fa`, `1`: `fb`, `2`: `fc`). -/
def finAt (V d : Nat) (m i : Nat) : F := (msg3 env (V - d + 2 + V) (1 + V) m).getD i zero

variable (env) in
/-- The value whose vanishing the outer phase asserts:
`reduced + Σ_m eq(τ, r) α^m Π_{v_m ≤ q < V} (1 + r_q) (fa_m fb_m + fc_m)`. -/
noncomputable def outerVal (V d M : Nat) (vm : Nat → Nat) : F :=
  add (cl env 3 (V - d + 2) 1 (qlamF env V d) V)
    (sumTo (fun m => mul (mul (mul (eqPoints (tauL env V d) (ptsL env V d)) (Dsig.BinField.npow (chAt env (V - d)) m))
        (pre (fun q => add one ((ptsL env V d).getD (vm m + q) zero)) (V - vm m)))
      (add (mul (finAt env V d m 0) (finAt env V d m 1)) (finAt env V d m 2))) M)

variable (env) in
/-- What the outer phase appends: `τ`, `α`, the skip message, `λ` (`headList`), the inverse
denominators, the Lagrange tables at `λ`, `Q(λ)` and the row rounds, the row point, the finals. -/
noncomputable def outerList (V d M : Nat) : List F :=
  headList env d V ++ (List.range 7).map (denVal env.node) ++ lagList env (chAt env (V - d + 1))
    ++ qlamF env V d :: (List.range V).flatMap (blk env 3 (V - d + 2) 1 (qlamF env V d))
    ++ ptsL env V d ++ finL env V d M

/-- `toNat` of the receiver's index arithmetic, far below `2^64`. -/
macro "idx" : tactic => `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat',
  UInt64.reduceToNat, len_def] at *); omega))

theorem range_getD (l : List F) : (List.range l.length).map (fun k => l.getD k zero) = l := by
  apply List.ext_getElem
  · simp
  · intro i _ h2; simp [List.getElem?_eq_getElem h2]

theorem vec_eq (s l : List F) (b n : Nat) (hn : l.length = n)
    (h : ∀ k, k < n → s.getD (b + k) zero = l.getD k zero) : vec s b n = l := by
  rw [← range_getD l, hn]
  exact List.map_congr_left fun k hk => h k (List.mem_range.1 hk)

theorem tauL_length (V d : Nat) (h : d ≤ V) : (tauL env V d).length = V := by simp [tauL]; omega

theorem ptsL_length (V d : Nat) : (ptsL env V d).length = V := by simp [ptsL]

/-- **The outer check's value.** On a list whose entries from `tau` are `τ`, at `tau + V` is
`α`, from `sB` the row point and from `fB` the finals, the value the compiled outer phase asserts
zero is `outerVal`, when `red` is the rounds' last claim. -/
theorem check_eq (t : Tok env) (red : F) (tau al sB fB V M : UInt64) (dN : Nat)
    (hV : V.toNat = nV env.w) (hM : M.toNat = nM env.w) (hVN : nV env.w < 104) (hMN : nM env.w ≤ 64)
    (hd : dN ≤ nV env.w) (hvm : ∀ m, m < nM env.w → vmOf env.w m ≤ nV env.w)
    (hb : tau.toNat < 2 ^ 40 ∧ sB.toNat < 2 ^ 40 ∧ fB.toNat < 2 ^ 40)
    (hal : al.toNat = tau.toNat + nV env.w)
    (hτ : ∀ k, k < nV env.w → t.s.getD (tau.toNat + k) zero = (tauL env (nV env.w) dN).getD k zero)
    (hα : t.s.getD (tau.toNat + nV env.w) zero = chAt env (nV env.w - dN))
    (hr : ∀ k, k < nV env.w → t.s.getD (sB.toNat + k) zero = (ptsL env (nV env.w) dN).getD k zero)
    (hf : ∀ m, m < nM env.w → ∀ i, i < 3 → t.s.getD (fB.toNat + 3 * m + i) zero = finAt env (nV env.w) dN m i)
    (hred : red = cl env 3 (nV env.w - dN + 2) 1 (qlamF env (nV env.w) dN) (nV env.w)) :
    (ArxC.Ops.add (H := Model env) red (ArxC.sum (H := Model env) M fun m =>
      ArxC.Ops.mul (ArxC.finW (H := Model env) t (ArxC.eqVec (H := Model env) t tau sB V) al sB V m
          (ArxC.kvOf (Model env) - 1 + ArxC.lpOf (Model env) m - ArxC.hvOf (Model env)))
        (ArxC.Ops.add (ArxC.Ops.mul (ArxC.Ops.get t (fB + 3 * m)) (ArxC.Ops.get t (fB + 3 * m + 1)))
          (ArxC.Ops.get t (fB + 3 * m + 2)))) : F)
      = outerVal env (nV env.w) dN (nM env.w) (vmOf env.w) := by
  rw [add_def, sum_eq, hM]
  unfold outerVal
  rw [hred]
  congr 1
  refine sumTo_congr _ fun k hk => ?_
  have hk' : k < 2 ^ 64 := by omega
  have hvmk : (ArxC.kvOf (Model env) - 1 + ArxC.lpOf (Model env) (UInt64.ofNat k) - ArxC.hvOf (Model env)).toNat
      = vmOf env.w k := rfl
  have hvk := hvm k hk
  unfold ArxC.finW
  simp only [mul_def, add_def, get_def]
  rw [pow_eq, eqVec_eq _ _ _ _ (by rw [hV]; omega) ⟨by omega, by omega⟩,
    onePlus_eq _ _ _ _ (UInt64.le_iff_toNat_le.2 (by rw [hvmk, hV]; omega)) (by rw [hV]; omega),
    u_ofNat hk', hal, hα, hvmk, hV,
    vec_eq _ _ _ _ (tauL_length _ _ hd) hτ, vec_eq _ _ _ _ (ptsL_length _ _) hr]
  have e0 : (fB + 3 * UInt64.ofNat k).toNat = fB.toNat + 3 * k + 0 := by idx
  have e1 : (fB + 3 * UInt64.ofNat k + 1).toNat = fB.toNat + 3 * k + 1 := by idx
  have e2 : (fB + 3 * UInt64.ofNat k + 2).toNat = fB.toNat + 3 * k + 2 := by idx
  rw [e0, e1, e2, hf k hk 0 (by omega), hf k hk 1 (by omega), hf k hk 2 (by omega)]
  congr 2
  refine pre_congr _ fun q hq => ?_
  rw [Nat.add_assoc, hr _ (by omega)]

theorem headList_split (d V : Nat) :
    headList env d V = tauL env V d ++ chAt env (V - d) :: (msgK env 128 (V - d + 1) 0 ++ [chAt env (V - d + 1)]) := by
  simp [headList, tauL, List.append_assoc]

theorem head_tau (s : List F) (d V k : Nat) (hd : d ≤ V) (hk : k < V) :
    (s ++ headList env d V).getD (s.length + k) zero = (tauL env V d).getD k zero := by
  rw [getD_mid, headList_split, getD_left _ _ _ (by rw [tauL_length _ _ hd]; exact hk)]

theorem head_alpha (s : List F) (d V : Nat) (hd : d ≤ V) :
    (s ++ headList env d V).getD (s.length + V) zero = chAt env (V - d) := by
  rw [getD_mid, headList_split, getD_cur _ _ _ 0 (by rw [tauL_length _ _ hd]; rfl)]
  simp

theorem head_msg (s : List F) (d V i : Nat) (hd : d ≤ V) (hi : i < 128) :
    (s ++ headList env d V).getD (s.length + V + 1 + i) zero = (msgK env 128 (V - d + 1) 0).getD i zero := by
  rw [show s.length + V + 1 + i = s.length + (V + (i + 1)) by omega, getD_mid, headList_split,
    getD_cur _ _ _ (i + 1) (by rw [tauL_length _ _ hd]), List.getD_cons_succ,
    getD_left _ _ _ (by simp [msgK]; omega)]

theorem head_lam (s : List F) (d V : Nat) (hd : d ≤ V) :
    (s ++ headList env d V).getD (s.length + V + 129) zero = chAt env (V - d + 1) := by
  rw [show s.length + V + 129 = s.length + (V + (128 + 1)) by omega, getD_mid, headList_split,
    getD_cur _ _ _ (128 + 1) (by rw [tauL_length _ _ hd]), List.getD_cons_succ,
    getD_cur _ _ _ 0 (by simp [msgK])]
  simp

/-- **`Q(λ)` at the model**: the compiled sum over the Lagrange table `lagTab` pushes after
`denTab`, of a list whose head holds the skip message at `al + 1` and `λ` at `lam`, is `qlamF`. -/
theorem qlam_gen (t5 : Tok env) (lam al : UInt64) (V d : Nat)
    (hlam : lam.toNat < t5.s.length) (hz : t5.s.getD lam.toNat zero = chAt env (V - d + 1))
    (hL : t5.s.length + 1034 < 2 ^ 64) (hal : al.toNat + 129 ≤ t5.s.length)
    (hmsg : ∀ i, i < 128 → t5.s.getD (al.toNat + 1 + i) zero = (msgK env 128 (V - d + 1) 0).getD i zero) :
    (ArxC.sum (H := Model env) 128 (fun i => ArxC.Ops.mul
        (ArxC.Ops.get (ArxC.lagTab (H := Model env) (ArxC.denTab (H := Model env) t5) lam) (al + 1 + i))
        (ArxC.Ops.get (ArxC.lagTab (H := Model env) (ArxC.denTab (H := Model env) t5) lam)
          (ArxC.Ops.len (H := Model env) (ArxC.denTab (H := Model env) t5) + ArxC.lagPW + i))) : F)
      = qlamF env V d := by
  rw [denTab_eq, Dsig.Verifier.ArxCLag.lagTab_eq _ lam (by simp; omega) (by simp; omega)]
  have hz' : (t5.s ++ (List.range 7).map (denVal env.node)).getD lam.toNat zero = chAt env (V - d + 1) := by
    rw [getD_left _ _ _ hlam, hz]
  simp only [hz']
  rw [sum_eq]
  unfold qlamF
  refine sumTo_congr _ fun i hi => ?_
  have hi' : i < 128 := by simpa using hi
  simp only [mul_def, get_def, len_def]
  have h1 : (al + 1 + UInt64.ofNat i).toNat = al.toNat + 1 + i := by idx
  have h2 : (UInt64.ofNat (t5.s ++ (List.range 7).map (denVal env.node)).length + ArxC.lagPW + UInt64.ofNat i).toNat
      = (t5.s ++ (List.range 7).map (denVal env.node)).length + 899 + i := by
    unfold ArxC.lagPW; simp only [List.length_append, List.length_map, List.length_range]; idx
  rw [h1, h2, getD_old _ _ _ (by simp; omega), getD_old _ _ _ (by omega), hmsg i hi',
    show t5.s ++ (List.range 7).map (denVal env.node) ++ lagList env (chAt env (V - d + 1))
      = t5.s ++ (List.range 7).map (denVal env.node) ++ lagList env (chAt env (V - d + 1)) ++ [] by simp,
    lagList_pw _ [] _ i hi']

/-- The compiled `top` after a run of rounds is the last claim `cl`. -/
theorem top_rounds (X : List F) (d n V : Nat) (q : F) (dd nn : Nat) (ok : Bool)
    (hL : X.length + 1 + 5 * V < 2 ^ 64) :
    (ArxC.top (H := Model env) (⟨X ++ q :: (List.range V).flatMap (blk env 3 d n q), dd, nn, ok⟩ : St F) : F)
      = cl env 3 d n q V := by
  obtain ⟨pre, hpre⟩ := rounds_last (env := env) 3 d n q V
  refine top_eq _ (X ++ pre) _ (by simp [hpre]) ?_
  have := flatMap_length (blk env 3 d n q) 5 (fun j => blk_length 3 d n q j) V
  simp only [List.length_append, List.length_cons, this]; omega

/-- Entry `|X| + 1 + 5 j + 3` after a run of rounds is round `j`'s challenge. -/
theorem rounds_chal (X : List F) (d n V : Nat) (q : F) (rest : List F) (j : Nat) (hj : j < V) :
    (X ++ q :: (List.range V).flatMap (blk env 3 d n q) ++ rest).getD (X.length + 1 + 5 * j + (5 - 2)) zero
      = chAt env (d + j) := by
  have hfl := flatMap_length (blk env 3 d n q) 5 (fun j => blk_length 3 d n q j) V
  rw [List.append_assoc, show X.length + 1 + 5 * j + (5 - 2) = X.length + ((5 * j + 3) + 1) by omega, getD_mid,
    List.cons_append, List.getD_cons_succ, getD_left _ _ _ (by rw [hfl]; omega),
    getD_flatMap _ 5 (fun j => blk_length 3 d n q j) V j 3 hj (by omega)]
  simp [blk, msgK, chAt]

/-- `pointOf` after a run of rounds pushes the rounds' challenges. -/
theorem points_eq (X : List F) (d n V : Nat) (q : F) (dd nn : Nat) (ok : Bool) (rc Vu : UInt64)
    (hrc : rc.toNat = X.length) (hV : Vu.toNat = V) (hL : X.length + 1 + 6 * V < 2 ^ 64) :
    ArxC.pointOf (H := Model env) (⟨X ++ q :: (List.range V).flatMap (blk env 3 d n q), dd, nn, ok⟩ : St F) rc 5 Vu
      = ⟨X ++ q :: (List.range V).flatMap (blk env 3 d n q) ++ (List.range V).map (fun j => chAt env (d + j)),
          dd, nn, ok⟩ := by
  have hfl := flatMap_length (blk env 3 d n q) 5 (fun j => blk_length 3 d n q j) V
  rw [pointOf_eq _ _ _ _ (by simp only [List.length_append, List.length_cons, hfl]; rw [hrc, hV]; simp; omega)
    (by simp) (by simp only [List.length_append, List.length_cons, hfl]; rw [hV]; omega)]
  simp only [hV, hrc, UInt64.reduceToNat]
  congr 2
  refine List.map_congr_left fun j hj => ?_
  have := rounds_chal (env := env) X d n V q [] j (List.mem_range.1 hj)
  simpa using this

/-- **The whole outer phase at the model.** From a state with nothing drawn or received, on
statement words `wordsOk` accepts and a scratch list below `2^32` entries, `ArxC.outer` appends
`outerList` (`τ`, `α`, the skip message, `λ`, the inverse denominators, the Lagrange tables at
`λ`, `Q(λ)` and the `V` row rounds, the row point, the `M` finals), has drawn
`(V - d) + 2 + V` challenges and received `1 + V + M` messages, and conjoins `outerVal = 0` to
the verdict. Hypotheses: `h0` and `hL` hold at the call in `receive` (the transcript starts
there and the list is empty), `hok` is the compiled check the Rust caller runs first. -/
theorem outer_eq (t0 : Tok env) (h0 : t0.d = 0 ∧ t0.n = 0) (hok : ArxC.wordsOk (Model env) = true)
    (hL : t0.s.length < 2 ^ 32) :
    ArxC.outer (H := Model env) t0 =
      ⟨t0.s ++ outerList env (nV env.w) (min (nV env.w) 8) (nM env.w),
        nV env.w - min (nV env.w) 8 + 2 + nV env.w, 1 + nV env.w + nM env.w,
        t0.ok && @decide (outerVal env (nV env.w) (min (nV env.w) 8) (nM env.w) (vmOf env.w) = zero)
          (Classical.propDecidable _)⟩ := by
  rw [wordsOk_model] at hok
  obtain ⟨hM1, hM64, hV, hvm, hv0⟩ := words_facts env.w hok
  have hVu : (ArxC.rowVars (H := Model env)).toNat = nV env.w := rfl
  have hMu : (ArxC.parts (Model env)).toNat = nM env.w := rfl
  have hdu : (if ArxC.rowVars (H := Model env) < 8 then ArxC.rowVars (H := Model env) else 8).toNat
      = min (nV env.w) 8 := by
    split
    · rename_i h; have := UInt64.lt_iff_toNat_lt.1 h; simp at this; omega
    · rename_i h; have := mt UInt64.lt_iff_toNat_lt.2 h; simp at this; simp; omega
  have hdV : (if ArxC.rowVars (H := Model env) < 8 then ArxC.rowVars (H := Model env) else 8)
      ≤ ArxC.rowVars (H := Model env) := UInt64.le_iff_toNat_le.2 (by rw [hdu, hVu]; omega)
  have hlen0 : (ArxC.Ops.len (H := Model env) t0).toNat = t0.s.length := by rw [len_def]; exact u_ofNat (by omega)
  have hal : (ArxC.Ops.len (H := Model env) t0 + ArxC.rowVars (H := Model env)).toNat = t0.s.length + nV env.w := by
    rw [u_add (by rw [hlen0, hVu]; omega), hlen0, hVu]
  have hlam : (ArxC.Ops.len (H := Model env) t0 + ArxC.rowVars (H := Model env) + 129).toNat
      = t0.s.length + nV env.w + 129 := by
    rw [u_add (by rw [hal]; simp; omega), hal]; rfl
  have hdN : min (nV env.w) 8 ≤ nV env.w := by omega
  have hhl := headList_length (env := env) (min (nV env.w) 8) (nV env.w) hdN
  unfold ArxC.outer
  simp only []
  rw [head_eq t0 h0 _ _ hdV, hdu, hVu]
  generalize ht5 : (⟨t0.s ++ headList env (min (nV env.w) 8) (nV env.w), nV env.w - min (nV env.w) 8 + 2, 1, t0.ok⟩
    : St F) = t5
  have hs5 : t5.s = t0.s ++ headList env (min (nV env.w) 8) (nV env.w) := by rw [← ht5]
  have hd5 : t5.d = nV env.w - min (nV env.w) 8 + 2 := by rw [← ht5]
  have hn5 : t5.n = 1 := by rw [← ht5]
  have hok5 : t5.ok = t0.ok := by rw [← ht5]
  have hz5 : t5.s.getD (ArxC.Ops.len (H := Model env) t0 + ArxC.rowVars (H := Model env) + 129).toNat zero
      = chAt env (nV env.w - min (nV env.w) 8 + 1) := by
    rw [hlam, hs5]; exact head_lam _ _ _ hdN
  rw [qlam_gen t5 (ArxC.Ops.len (H := Model env) t0 + ArxC.rowVars (H := Model env) + 129)
    (ArxC.Ops.len (H := Model env) t0 + ArxC.rowVars (H := Model env)) (nV env.w) (min (nV env.w) 8)
    (by rw [hlam, hs5]; simp; omega) hz5 (by rw [hs5]; simp; omega) (by rw [hal, hs5]; simp; omega)
    (fun i hi => by rw [hal, hs5]; exact head_msg _ _ _ _ hdN hi)]
  rw [rows_eq t5 (ArxC.Ops.len (H := Model env) t0 + ArxC.rowVars (H := Model env) + 129) _
    (ArxC.rowVars (H := Model env)) (by rw [hlam, hs5]; simp; omega) (by rw [hs5, hVu]; simp; omega)]
  rw [denTab_eq, Dsig.Verifier.ArxCLag.lagTab_eq _ _ (by rw [hlam, hs5]; simp; omega) (by rw [hs5]; simp; omega)]
  rw [hz5, hd5, hn5, hVu, hok5]
  have hl5 : t5.s.length = t0.s.length + nV env.w + 130 := by rw [hs5, List.length_append, hhl]; omega
  rw [top_rounds (hL := ?hTop), points_eq (hrc := ?hrc) (hV := hVu) (hL := ?hLp), recvs_eq, assertZero_def]
  · congr 1
    · rw [hs5, hMu]; simp only [outerList, finL, ptsL, List.append_assoc, List.cons_append]
    · have hfl := flatMap_length (blk env 3 (nV env.w - min (nV env.w) 8 + 2) 1 (qlamF env (nV env.w) (min (nV env.w) 8))) 5 (fun j => blk_length _ _ _ _ j) (nV env.w)
      have hX7l :
        (t5.s ++ List.map (denVal env.node) (List.range 7)
          ++ lagList env (chAt env (nV env.w - min (nV env.w) 8 + 1)) ++ qlamF env (nV env.w) (min (nV env.w) 8)
          :: List.flatMap (blk env 3 (nV env.w - min (nV env.w) 8 + 2) 1 (qlamF env (nV env.w) (min (nV env.w) 8))) (List.range (nV env.w))).length
           = t0.s.length + nV env.w + 1165 + 5 * nV env.w := by
        simp only [List.length_append, List.length_cons, List.length_map, List.length_range, lagList_length, hfl, hl5]
        omega
      have hXpre : ∀ n, n < t5.s.length →
        (t5.s ++ List.map (denVal env.node) (List.range 7)
          ++ lagList env (chAt env (nV env.w - min (nV env.w) 8 + 1)) ++ qlamF env (nV env.w) (min (nV env.w) 8)
          :: List.flatMap (blk env 3 (nV env.w - min (nV env.w) 8 + 2) 1 (qlamF env (nV env.w) (min (nV env.w) 8))) (List.range (nV env.w))).getD n zero = t5.s.getD n zero := fun n hn => by
        simp only [List.append_assoc]; exact getD_left _ _ _ hn
      generalize
        (t5.s ++ List.map (denVal env.node) (List.range 7)
          ++ lagList env (chAt env (nV env.w - min (nV env.w) 8 + 1)) ++ qlamF env (nV env.w) (min (nV env.w) 8)
          :: List.flatMap (blk env 3 (nV env.w - min (nV env.w) 8 + 2) 1 (qlamF env (nV env.w) (min (nV env.w) 8))) (List.range (nV env.w))) = X7
        at hX7l hXpre ⊢
      have hP7 : (List.map (fun j => chAt env (nV env.w - min (nV env.w) 8 + 2 + j)) (List.range (nV env.w))) = ptsL env (nV env.w) (min (nV env.w) 8) := rfl
      have hP7l : (ptsL env (nV env.w) (min (nV env.w) 8)).length = nV env.w := ptsL_length _ _
      rw [hP7]
      rw [check_eq (dN := min (nV env.w) 8) (hV := hVu) (hM := hMu) (hVN := hV) (hMN := hM64) (hd := hdN)
        (hvm := hvm) (hb := ?hb) (hal := by rw [hal, hlen0]) (hτ := ?htau) (hα := ?halpha) (hr := ?hr) (hf := ?hf) (hred := rfl)]
      case hb =>
        refine ⟨by rw [hlen0]; omega, ?_, ?_⟩
        · simp only [len_def]
          rw [u_ofNat (by rw [hX7l]; omega), hX7l]; omega
        · simp only [len_def]
          rw [u_ofNat (by simp only [List.length_append, hX7l, hP7l]; omega)]
          simp only [List.length_append, hX7l, hP7l]; omega
      case htau =>
        intro k hk
        simp only []
        rw [hlen0, List.append_assoc, getD_left _ _ _ (by rw [hX7l]; omega), hXpre _ (by omega), hs5]
        exact head_tau _ _ _ _ hdN hk
      case halpha =>
        simp only []
        rw [hlen0, List.append_assoc, getD_left _ _ _ (by rw [hX7l]; omega), hXpre _ (by omega), hs5]
        exact head_alpha _ _ _ hdN
      case hr =>
        intro k hk
        simp only [len_def]
        rw [u_ofNat (by rw [hX7l]; omega), getD_left _ _ _ (by simp only [List.length_append, hP7l]; omega),
          getD_mid]
      case hf =>
        intro m hm i hi
        simp only [len_def]
        rw [u_ofNat (by simp only [List.length_append, hX7l, hP7l]; omega), getD_cur _ _ _ (3 * m + i) (by omega),
          getD_flatMap _ 3 (fun j => msg3_length _ _ j) _ m i (by rw [hMu]; exact hm) hi]
        rfl
  case hTop => simp only [List.length_append, List.length_map, List.length_range, lagList_length, hl5]; omega
  case hrc => simp only [len_def, List.length_append, List.length_map, List.length_range, lagList_length]; idx
  case hLp => simp only [List.length_append, List.length_map, List.length_range, lagList_length, hl5]; omega

end outer

/-! ## The positions phase conjoins one check -/

section okay

variable {F : Type} [LawfulField F] {env : Env F}

omit [LawfulField F] in
theorem loop_ok {α : Type} (ok : α → Bool) (n : UInt64) (f : α → UInt64 → α) (acc : α)
    (hf : ∀ a i, ok (f a i) = ok a) : ok (ArxC.loop n f 0 acc) = ok acc := by
  rw [loop_eq]
  generalize List.range n.toNat = l
  induction l generalizing acc with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih, hf]

theorem ok_pushAll (t : Tok env) (n : UInt64) (f : Tok env → UInt64 → Model env) :
    (ArxC.pushAll t n f).ok = t.ok :=
  loop_ok St.ok n _ t fun _ _ => rfl

@[simp] theorem ok_recv (t : Tok env) (tag k : UInt64) : (ArxC.Ops.recv (H := Model env) t tag k).ok = t.ok := rfl

@[simp] theorem ok_draw (t : Tok env) : (ArxC.Ops.draw (H := Model env) t).ok = t.ok := rfl

@[simp] theorem ok_push (t : Tok env) (h : Model env) : (ArxC.Ops.push t h).ok = t.ok := rfl

theorem ok_sideTabs (t : Tok env) (bw g eb he : UInt64) : (ArxC.sideTabs (H := Model env) t bw g eb he).ok = t.ok := by
  unfold ArxC.sideTabs; simp only [ok_pushAll]

theorem ok_pointOf (t : Tok env) (rb w vars : UInt64) : (ArxC.pointOf (H := Model env) t rb w vars).ok = t.ok := by
  unfold ArxC.pointOf; simp only [ok_pushAll]

theorem ok_quadRounds (t : Tok env) (dn : UInt64) (claim : F) (vars tag : UInt64) :
    (ArxC.quadRounds (H := Model env) t dn claim vars tag).ok = t.ok := by
  unfold ArxC.quadRounds
  rw [loop_ok St.ok vars _ _ (fun a i => by rfl)]
  rfl

@[simp] theorem ok_vadd (t : Tok env) (xb yb zb n : UInt64) :
    (ArxC.Ops.vadd (H := Model env) t xb yb zb n).ok = t.ok := rfl

@[simp] theorem ok_eqPush (t : Tok env) (b n : UInt64) : (ArxC.Ops.eqPush (H := Model env) t b n).ok = t.ok := rfl

theorem ok_linSegs (tb lo nv RB Z o : UInt64) :
    ∀ k s (t : Tok env), (ArxC.wOf (Model env) - s).toNat = k →
      (ArxC.linSegs (H := Model env) t tb lo nv RB Z o s).ok = t.ok := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro s t hk
    rw [ArxC.linSegs]
    split
    · rename_i h
      rw [ih _ (by rw [← hk]; exact ArxC.seg_lt h) _ _ rfl]
      rfl
    · rfl

theorem ok_opRegs (t : Tok env) (tb lo nv RB Z o a : UInt64) :
    (ArxC.opRegs (H := Model env) t tb lo nv RB Z o a).ok = t.ok := by
  unfold ArxC.opRegs
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · exact ok_linSegs tb lo nv RB Z o _ 0 t rfl
      · split <;> (try split) <;> rfl

theorem ok_regsFrom_k (tb lo nv RB Z : UInt64) :
    ∀ k o a (t : Tok env), (ArxC.nOps (Model env) - o).toNat = k →
      (ArxC.regsFrom (H := Model env) t tb lo nv RB Z o a).ok = t.ok := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro o a t hk
    rw [ArxC.regsFrom]
    split
    · rename_i h
      rw [ih _ (by rw [← hk]; exact ArxC.sub_succ_lt h) (o + 1) _ _ rfl]
      split
      · exact ok_opRegs t tb lo nv RB Z o a
      · exact ok_pushAll _ _ _
    · rfl

theorem ok_regsFrom (t : Tok env) (tb lo nv RB Z o a : UInt64) :
    (ArxC.regsFrom (H := Model env) t tb lo nv RB Z o a).ok = t.ok :=
  ok_regsFrom_k tb lo nv RB Z _ o a t rfl

omit [LawfulField F] in
theorem ok_ite (c : Prop) [Decidable c] (a b : St F) : (if c then a else b).ok = if c then a.ok else b.ok := by
  split <;> rfl

theorem ok_keyCst (t : Tok env) (bw g sB : UInt64) : (ArxC.keyCst (H := Model env) t bw g sB).ok = t.ok := by
  unfold ArxC.keyCst; simp only [ok_push, ok_sideTabs]

theorem ok_keyW (t : Tok env) (bw g sB rho : UInt64) : (ArxC.keyW (H := Model env) t bw g sB rho).ok = t.ok := by
  unfold ArxC.keyW
  simp only [ok_push, ok_pushAll, ok_sideTabs, ok_ite, ite_self, ok_regsFrom, ok_eqPush]

/-- **The positions phase only conjoins its check**: the receiver's verdict is the outer
phase's and one more assertion. -/
theorem receive_ok (t0 : Tok env) :
    ∃ h : F, (ArxC.receive (H := Model env) t0).ok
      = ((ArxC.outer (H := Model env) t0).ok && @decide (h = zero) (Classical.propDecidable _)) := by
  unfold ArxC.receive
  simp only [ok_pushAll, assertZero_def, ok_keyCst, ok_keyW, ok_pointOf, ok_quadRounds, ok_recv, ok_draw]
  exact ⟨_, rfl⟩

end okay

/-! ## The outer phase is `skipZerocheck`'s run -/

section skip

variable {CF : Dsig.BinField.ChallengeField}
-- `E`: the challenge field's elements.
set_option hygiene false in
local notation "E" => Dsig.BinField.ChallengeField.E CF
variable {pins : Dsig.Compiler.ArxPinned.Pinned CF}
open Dsig.Compiler.ArxSkipSound (qAt Rows FinOut Ctx skipZerocheck finCheck finalClaim finW onePlusProd tauOf
  rv regOk finOut)
open Dsig.Spine.IntMulSound (Strat Red)
open Dsig.Compiler.ArxSkipSound (skipPt)

/-- **The prover's messages as the strategy `skipZerocheck` takes**, at the steps it tags: `1`
the skip message (128 values), `2` a row round in coefficient form (`coeffStrategy` of the
values the prover sends at the nodes, along the claims from `Q(λ)`), `3` the `M` parts' finals
(three values each). `p` is the list of challenges drawn before the message. -/
noncomputable def stratOf (env : Env E) (V M : Nat) : Strat E := fun p k =>
  if k = 1 then (List.range 128).map fun i => (env.P p 0).getD i zero
  else if k = 2 then (coeffStrategy env.node (roundQ env 3 1 (p.take (V - min V 8 + 2))) (fun _ => 3)
      (qAt ((List.range 128).map fun i => (env.P (p.take (V - min V 8 + 1)) 0).getD i zero)
        (p.getD (V - min V 8 + 1) zero)) (p.drop (V - min V 8 + 2))).coeffs
  else if k = 3 then
    (List.range M).flatMap fun m => (List.range 3).map fun i => (env.P p (1 + V + m)).getD i zero
  else []

/-- What `skipZerocheck` is left with on the challenges `rs` (`ρ`, `α`, `λ`, the row point) and
the finals of `stratOf`. -/
noncomputable def outOf (env : Env E) (V M : Nat) (tab : Nat → Rows) (rs : List E) : FinOut CF :=
  ⟨⟨tab, rs.take (V - min V 8), rs.getD (V - min V 8) zero, rs.getD (V - min V 8 + 1) zero⟩,
    rs.drop (V - min V 8 + 2), fun m => (stratOf env V M rs 3).getD (3 * m) zero,
    fun m => (stratOf env V M rs 3).getD (3 * m + 1) zero, fun m => (stratOf env V M rs 3).getD (3 * m + 2) zero⟩

theorem pre_cons (D : Nat → E) : ∀ n, pre D (n + 1) = mul (D 0) (pre (fun k => D (k + 1)) n)
  | 0 => by show mul one (D 0) = mul (D 0) one; rw [one_mul, mul_one]
  | n + 1 => by
    show mul (pre D (n + 1)) (D (n + 1)) = mul (D 0) (mul (pre (fun k => D (k + 1)) n) (D (n + 1)))
    rw [pre_cons D n, mul_assoc]

theorem foldl_onePlus_pre : ∀ (l : List E) (acc : E),
    l.foldl (fun acc t => mul acc (add one t)) acc = mul acc (pre (fun q => add one (l.getD q zero)) l.length)
  | [], acc => by show acc = mul acc one; rw [mul_one]
  | x :: l, acc => by
    rw [List.foldl_cons, foldl_onePlus_pre l, List.length_cons, pre_cons, mul_assoc]
    rfl

theorem onePlusProd_pre (l : List E) : onePlusProd l = pre (fun q => add one (l.getD q zero)) l.length := by
  unfold onePlusProd; rw [foldl_onePlus_pre, one_mul]

theorem ch_take (env : Env E) (B C : List E) (hch : env.ch = B ++ C) : env.ch.take B.length = B := by
  rw [hch, List.take_left]

theorem ch_getD (env : Env E) (B C : List E) (hch : env.ch = B ++ C) (i : Nat) (hi : i < B.length) :
    chAt env i = B.getD i zero := by
  unfold chAt; rw [hch, getD_left _ _ _ hi]

theorem vsOf_length (w : UInt64 → UInt64) : (vsOf w).length = nM w := by simp [vsOf]

theorem rv_vsOf (w : UInt64 → UInt64) (m : Nat) (hm : m < nM w) : rv (vsOf w) m = vmOf w m := by
  simp [rv, vsOf, hm]

theorem tauL_eq (env : Env E) (hp : ∀ i, i < 8 → env.pinPt i = pins.point.getD i zero) (hc : pins.count = 8)
    (ρ : List E) (α lam : E) (rr R : List E) (hρ : ρ.length = nV env.w - min (nV env.w) 8)
    (hch : env.ch = ρ ++ α :: lam :: rr ++ R) :
    tauL env (nV env.w) (min (nV env.w) 8) = tauOf pins (nV env.w) ρ := by
  unfold tauL tauOf Dsig.Compiler.ArxSkipSound.pin
  rw [hc, Nat.min_comm 8 (nV env.w)]
  congr 1
  · apply List.ext_getElem
    · simp [pins.point_length, hc]
    · intro i h1 _
      have hi : i < min (nV env.w) 8 := by simpa using h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_take]
      rw [hp i (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show i < pins.point.length by rw [pins.point_length, hc]; omega)]
      rfl
  · apply List.ext_getElem
    · simp [hρ]
    · intro i _ h2
      simp only [List.getElem_map, List.getElem_range]
      rw [ch_getD env _ _ hch _ (by simp; omega), getD_left _ _ _ h2,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      rfl

theorem ptsL_eq (env : Env E) (ρ : List E) (α lam : E) (rr R : List E)
    (hρ : ρ.length = nV env.w - min (nV env.w) 8) (hrr : rr.length = nV env.w)
    (hch : env.ch = ρ ++ α :: lam :: rr ++ R) : ptsL env (nV env.w) (min (nV env.w) 8) = rr := by
  apply List.ext_getElem
  · simp [ptsL, hrr]
  · intro j _ h2
    simp only [ptsL, List.getElem_map, List.getElem_range]
    rw [ch_getD env _ _ hch _ (by simp; omega), getD_cur _ _ _ (j + 2) (by omega)]
    show rr.getD j zero = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rfl

theorem finAt_eq (env : Env E) (ρ : List E) (α lam : E) (rr R : List E)
    (hρ : ρ.length = nV env.w - min (nV env.w) 8) (hrr : rr.length = nV env.w)
    (hch : env.ch = ρ ++ α :: lam :: rr ++ R) (m : Nat) (hm : m < nM env.w) (i : Nat) (hi : i < 3) :
    finAt env (nV env.w) (min (nV env.w) 8) m i
      = (stratOf env (nV env.w) (nM env.w) (ρ ++ α :: lam :: rr) 3).getD (3 * m + i) zero := by
  have ht : env.ch.take (nV env.w - min (nV env.w) 8 + 2 + nV env.w) = ρ ++ α :: lam :: rr := by
    rw [show nV env.w - min (nV env.w) 8 + 2 + nV env.w = (ρ ++ α :: lam :: rr).length by simp; omega]
    exact ch_take env _ _ hch
  have h3 : stratOf env (nV env.w) (nM env.w) (ρ ++ α :: lam :: rr) 3 = (List.range (nM env.w)).flatMap
      fun m => (List.range 3).map fun i => (env.P (ρ ++ α :: lam :: rr) (1 + nV env.w + m)).getD i zero := rfl
  rw [h3, getD_flatMap _ 3 (fun _ => by simp) _ m i hm hi]
  unfold finAt msg3
  simp [ht, hi]

/-- **`outerVal` is the last check of `skipZerocheck`**: `reduced + finalClaim` with `τ = pin ++ ρ`,
the row point `rr`, `α`, and the finals as `finCheck` reads them from `stratOf`. Hypotheses: the
environment's skip points and pinned coordinates are `ArxSkipSound.skipPt CF` and the field's pinned point `pins.point` (the
kernel contract of `ax_skip_pt`, `ax_pin_pt`); `wordsOk`; the challenges begin with
`ρ, α, λ, rr`. -/
theorem outerVal_eq (env : Env E) (hs : env.skipPt = skipPt CF)
    (hp : ∀ i, i < 8 → env.pinPt i = pins.point.getD i zero) (hc : pins.count = 8) (hok : ArxC.wordsOk (Model env) = true)
    (ρ : List E) (α lam : E) (rr R : List E) (hρ : ρ.length = nV env.w - min (nV env.w) 8)
    (hrr : rr.length = nV env.w) (hch : env.ch = ρ ++ α :: lam :: rr ++ R) :
    outerVal env (nV env.w) (min (nV env.w) 8) (nM env.w) (vmOf env.w)
      = add (cl env 3 (ρ.length + 2) 1 (qAt (msgK env 128 (ρ.length + 1) 0) lam) rr.length)
          (finalClaim (vsOf env.w) (tauOf pins (nV env.w) ρ) rr α
            (fun m => (stratOf env (nV env.w) (nM env.w) (ρ ++ α :: lam :: rr) 3).getD (3 * m) zero)
            (fun m => (stratOf env (nV env.w) (nM env.w) (ρ ++ α :: lam :: rr) 3).getD (3 * m + 1) zero)
            (fun m => (stratOf env (nV env.w) (nM env.w) (ρ ++ α :: lam :: rr) 3).getD (3 * m + 2) zero)) := by
  rw [wordsOk_model] at hok
  obtain ⟨hM1, hM64, hV, hvm, hv0⟩ := words_facts env.w hok
  have hchl : env.ch = (ρ ++ α :: lam :: rr) ++ R := hch
  have hα : chAt env (nV env.w - min (nV env.w) 8) = α := by
    rw [ch_getD env _ _ hchl _ (by simp; omega), ← hρ, getD_cur _ _ _ 0 (by simp)]; rfl
  have hlam : chAt env (nV env.w - min (nV env.w) 8 + 1) = lam := by
    rw [ch_getD env _ _ hchl _ (by simp; omega), ← hρ, getD_cur _ _ _ 1 (by simp)]; rfl
  have hq : qlamF env (nV env.w) (min (nV env.w) 8) = qAt (msgK env 128 (ρ.length + 1) 0) lam := by
    unfold qlamF qAt
    rw [hlam, hρ]
    exact sumTo_congr _ fun i hi => by rw [Dsig.Verifier.ArxCLag.pwOf_eq env hs lam i hi]
  have htau := tauL_eq env hp hc ρ α lam rr R hρ hch
  have hpts := ptsL_eq env ρ α lam rr R hρ hrr hch
  unfold outerVal finalClaim
  rw [hq, hρ, hrr, vsOf_length]
  refine congrArg (add _) (sumTo_congr _ fun m hm => ?_)
  unfold Dsig.Compiler.ArxSkipSound.finW
  rw [mul_comm, htau, hpts, hα, rv_vsOf _ _ hm, onePlusProd_pre, List.length_drop, hrr]
  have hvmm := hvm m hm
  have hfin := fun i (hi : i < 3) => finAt_eq env ρ α lam rr R hρ hrr hch m hm i hi
  rw [hfin 0 (by omega), hfin 1 (by omega), hfin 2 (by omega), Nat.add_zero]
  refine congrArg (mul _) (congrArg (mul _) (pre_congr _ fun q _ => ?_))
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/- The skip points `cst (iota j)` for `j < 256`, folded the way the Rust test
`arx::lean::tests::the_kernels_return_the_lean_constants` folds `SkipDomain::point(j)`: the two
sides of the kernel contract `outer_model`'s `hs` names. -/
#guard (List.range 256).foldl (fun c v => (c * 1099511628211 + Dsig.Compiler.ArxSkip.iota v) % 2 ^ 64) 0
  = 5993747330935371520

/-- **The compiled outer phase accepts exactly when `skipZerocheck` does.** At the model over
`E`, from a fresh state with an accepted verdict, on statement words `wordsOk` accepts: when the
first `(V - d) + 2 + V` challenges are `rs`, `ArxC.outer` accepts if and only if
`ArxSkipSound.skipZerocheck V vs` (`vs` the parts' row variables, largest first) runs on `rs`
against `stratOf` (the prover's messages, in coefficient form for the rounds) to `outOf`, for
any tables `tab` (the run reads them only in its claims).

Hypotheses, and who discharges them: `hs`, `hp` say the kernels `ax_skip_pt` and `ax_pin_pt`
return `ArxSkipSound.skipPt CF` and the field's pinned point `pins.point`, `hn0`, `hn1`, `hnd` that `ax_node` returns the
interpolation nodes `0`, `1` and two more distinct ones (`Field::domain_node`): the kernel
contract of `dsig-slab/src/arx/lean.rs`, outside the proof (its test
`the_kernels_return_the_lean_constants` compares the three kernels with these values).
`hok` is the compiled `wordsOk`, which the Rust caller runs first; `h0`, `ht0`, `hL` hold at the
call in `receive`; `hrs`, `hch` name the challenges. -/
theorem outer_model (env : Env E) (hs : env.skipPt = skipPt CF)
    (hp : ∀ i, i < 8 → env.pinPt i = pins.point.getD i zero) (hc : pins.count = 8)
    (hn0 : env.node 0 = zero) (hn1 : env.node 1 = one) (hnd : NodesDistinct env.node 4)
    (hok : ArxC.wordsOk (Model env) = true) (t0 : Tok env) (h0 : t0.d = 0 ∧ t0.n = 0) (ht0 : t0.ok = true)
    (hL : t0.s.length < 2 ^ 32) (rs R : List E)
    (hrs : rs.length = nV env.w - min (nV env.w) 8 + 2 + nV env.w) (hch : env.ch = rs ++ R) (tab : Nat → Rows) :
    (ArxC.outer (H := Model env) t0).ok = true ↔
      (skipZerocheck pins (nV env.w) (vsOf env.w)).run (stratOf env (nV env.w) (nM env.w)) tab rs
        = some (outOf env (nV env.w) (nM env.w) tab rs) := by
  rw [outer_eq t0 h0 hok hL]
  simp only [ht0, Bool.true_and, decide_eq_true_iff]
  obtain ⟨ρ, α, lam, rr, rfl, hρ, hrr⟩ : ∃ ρ α lam rr, rs = ρ ++ α :: lam :: rr ∧
      ρ.length = nV env.w - min (nV env.w) 8 ∧ rr.length = nV env.w := by
    refine ⟨rs.take (nV env.w - min (nV env.w) 8), rs.getD (nV env.w - min (nV env.w) 8) zero,
      rs.getD (nV env.w - min (nV env.w) 8 + 1) zero, rs.drop (nV env.w - min (nV env.w) 8 + 2), ?_, ?_, ?_⟩
    · have h1 : nV env.w - min (nV env.w) 8 < rs.length := by omega
      have h2 : nV env.w - min (nV env.w) 8 + 1 < rs.length := by omega
      conv => lhs; rw [← List.take_append_drop (nV env.w - min (nV env.w) 8) rs]
      rw [List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h2]
      rfl
    · simp; omega
    · simp; omega
  simp only [skipZerocheck, Red.comp, Dsig.Compiler.ArxSkipSound.pinRed, Dsig.Spine.IntMulSound.vzeroRed,
    Dsig.Compiler.ArxSkipSound.alphaRed, Dsig.Compiler.ArxSkipSound.vpowRed, Dsig.Compiler.ArxSkipSound.skipRed,
    Dsig.Compiler.ArxSkipSound.rowsRed, Dsig.Spine.IntMulSound.scRed, Dsig.Compiler.ArxSkipSound.finRed, Red.step]
  have htr : List.take (nV env.w) rr = rr := List.take_of_length_le (by omega)
  simp only [hc, Nat.min_comm 8 (nV env.w), ← hρ, List.drop_left, List.take_left, List.drop_one, List.take_one,
    List.tail_cons, List.head?_cons, Option.toList_some, List.append_nil, htr, List.headD_cons,
    Compiler.ArxSkipSound.skipRun]
  have hchl : env.ch = (ρ ++ [α]) ++ (lam :: rr ++ R) := by rw [hch]; simp
  have hmk : msgK env 128 (ρ.length + 1) 0 = (List.range 128).map fun i => (env.P (ρ ++ [α]) 0).getD i zero := by
    unfold msgK
    rw [show ρ.length + 1 = (ρ ++ [α]).length by simp, ch_take env _ _ hchl]
  have hm1 : stratOf env (nV env.w) (nM env.w) (ρ ++ [α]) 1 = msgK env 128 (ρ.length + 1) 0 := by
    rw [hmk]; rfl
  have hq2 : (fun pref => ({ coeffs := stratOf env (nV env.w) (nM env.w) (ρ ++ ([α] ++ ([lam] ++ pref))) 2 }
      : Dsig.Piop.UniPoly E))
      = coeffStrategy env.node (roundQ env 3 1 (ρ ++ [α, lam])) (fun _ => 3) (qAt (msgK env 128 (ρ.length + 1) 0) lam) := by
    funext pref
    have e1 : (ρ ++ ([α] ++ ([lam] ++ pref))).take (nV env.w - min (nV env.w) 8 + 2) = ρ ++ [α, lam] := by
      rw [← hρ, List.take_length_add_append]; rfl
    have e2 : (ρ ++ ([α] ++ ([lam] ++ pref))).take (nV env.w - min (nV env.w) 8 + 1) = ρ ++ [α] := by
      rw [← hρ, List.take_length_add_append]; rfl
    have e3 : (ρ ++ ([α] ++ ([lam] ++ pref))).getD (nV env.w - min (nV env.w) 8 + 1) zero = lam := by
      rw [← hρ, getD_cur _ _ _ 1 rfl]; rfl
    have e4 : (ρ ++ ([α] ++ ([lam] ++ pref))).drop (nV env.w - min (nV env.w) 8 + 2) = pref := by
      rw [← hρ, List.drop_length_add_append]; rfl
    show ({ coeffs := (if (2 : Nat) = 1 then _ else if (2 : Nat) = 2 then _ else _) } : Dsig.Piop.UniPoly E) = _
    rw [ite_eq_right (by decide), ite_eq_left rfl, e1, e2, e3, e4, ← hmk]
  have hsc := cl_scRun (env := env) 3 (ρ.length + 2) 1 (by omega) (qAt (msgK env 128 (ρ.length + 1) 0) lam)
    (ρ ++ [α, lam]) rr R (by simp) (by rw [hch]; simp) hn0 hn1 hnd
  have hlen : (msgK env 128 (ρ.length + 1) 0).length = 128 := by simp [msgK]
  rw [hm1, ite_eq_left hlen]
  simp only []
  rw [hq2, hsc]
  simp only [Option.map_some, List.singleton_append]
  have h3l : (stratOf env (nV env.w) (nM env.w) (ρ ++ α :: lam :: rr) 3).length = 3 * (vsOf env.w).length := by
    rw [vsOf_length]
    exact flatMap_length _ 3 (fun _ => by simp) _
  have hout : outOf env (nV env.w) (nM env.w) tab (ρ ++ α :: lam :: rr)
      = ⟨⟨tab, ρ, α, lam⟩, rr, fun m => (stratOf env (nV env.w) (nM env.w) (ρ ++ α :: lam :: rr) 3).getD (3 * m) zero,
        fun m => (stratOf env (nV env.w) (nM env.w) (ρ ++ α :: lam :: rr) 3).getD (3 * m + 1) zero,
        fun m => (stratOf env (nV env.w) (nM env.w) (ρ ++ α :: lam :: rr) 3).getD (3 * m + 2) zero⟩ := by
    unfold outOf
    rw [← hρ]
    simp
  rw [hout, outerVal_eq env hs hp hc hok ρ α lam rr R hρ hrr hch]
  unfold finCheck
  simp only [h3l, true_and]
  constructor
  · intro h; rw [ite_eq_left h]
  · intro h
    by_cases hne : add (cl env 3 (ρ.length + 2) 1 (qAt (msgK env 128 (ρ.length + 1) 0) lam) rr.length)
        (finalClaim (vsOf env.w) (tauOf pins (nV env.w) ρ) rr α
          (fun m => (stratOf env (nV env.w) (nM env.w) (ρ ++ α :: lam :: rr) 3).getD (3 * m) zero)
          (fun m => (stratOf env (nV env.w) (nM env.w) (ρ ++ α :: lam :: rr) 3).getD (3 * m + 1) zero)
          (fun m => (stratOf env (nV env.w) (nM env.w) (ρ ++ α :: lam :: rr) 3).getD (3 * m + 2) zero)) = zero
    · exact hne
    · rw [ite_eq_right hne] at h; cases h

/-- **Soundness of the compiled receiver's outer phase, counted.** For statement words `w` that
the compiled `ArxC.wordsOk` accepts, row tables `tab` of the parts (`2^(v_m)` rows each, `vs` the
parts' row variables the words give, largest first) not all satisfying `A ∧ B = C`
(`regOk vs tab = false`), and any prover strategy `P` (message `n` after the challenges drawn so
far): among the challenge tuples `rs` of length `N = (V - d) + 2 + V` drawn from a duplicate-free
list `S`, those on which **`ArxC.receive` accepts** at the model (any field operations and
transcript as the model reads them, the challenges `rs` then any `R`) and the parts' finals are
the true extensions of the tables at `(λ, r[..v_m])` (`finOut` of what the run leaves) are at most
a `((V - d) + (M - 1) + 255 + 3 V) / |S|` fraction.

The theorem is about `ArxC.receive`, the definition the native receiver runs, at the model
instance. Hypotheses: `hp`, `hn0`, `hn1`, `hnd` are the kernel contract of `ax_pin_pt` and
`ax_node` (the test `arx::lean::tests::the_kernels_return_the_lean_constants`; the skip points are
fixed to `skipPt CF` in the environment, the same contract for `ax_skip_pt`); `hok` is the
compiled `wordsOk` the Rust caller runs before `receive`; `hS` is the challenge set (all of `E`);
`ht` is the case the count is about. Not covered: the positions phase's reduction of the finals
to the committed slot (its check is conjoined, `receive_ok`), Fiat–Shamir, the hiding mode. -/
theorem receive_sound (node pin : Nat → E) (w : UInt64 → UInt64) (P : List E → Nat → List E) (R : List E)
    (hp : ∀ i, i < 8 → pin i = pins.point.getD i zero) (hc : pins.count = 8) (hn0 : node 0 = zero) (hn1 : node 1 = one)
    (hnd : NodesDistinct node 4) (hok : ArxC.wordsOk (Wd w) = true)
    (S : List E) (hS : S.Nodup) (tab : Nat → Rows) (ht : regOk (vsOf w) tab = false) :
    ((tuples S ((nV w - min 8 (nV w)) + 1 + 1 + nV w)).filter (fun rs =>
        (ArxC.receive (H := Model (⟨node, skipPt CF, pin, w, P, rs ++ R⟩ : Env E)) ⟨[], 0, 0, true⟩).ok &&
          finOut pins (nV w) (vsOf w) (outOf ⟨node, skipPt CF, pin, w, P, rs ++ R⟩ (nV w) (nM w) tab rs))).length
        * S.length
      ≤ ((nV w - min 8 (nV w)) + (nM w - 1) + 255 + 3 * nV w) * S.length ^ ((nV w - min 8 (nV w)) + 1 + 1 + nV w) := by
  obtain ⟨_, _, _, hvm, _⟩ := words_facts w hok
  have hvs : ∀ m, m < (vsOf w).length → rv (vsOf w) m ≤ nV w := fun m hm => by
    rw [vsOf_length] at hm; rw [rv_vsOf w m hm]; exact hvm m hm
  have hcount := Dsig.Compiler.ArxSkipSound.skipZerocheck_count pins (nV w) (vsOf w) hvs S hS
    (stratOf ⟨node, skipPt CF, pin, w, P, []⟩ (nV w) (nM w)) tab ht
  rw [vsOf_length, hc] at hcount
  refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ fun rs hrs hacc => ?_)) hcount
  have hlen := tuples_length S _ rs hrs
  simp only [Bool.and_eq_true] at hacc
  obtain ⟨hrec, hfin⟩ := hacc
  obtain ⟨h, hh⟩ := receive_ok (env := (⟨node, skipPt CF, pin, w, P, rs ++ R⟩ : Env E)) ⟨[], 0, 0, true⟩
  rw [hh, Bool.and_eq_true] at hrec
  have hrun := (outer_model ⟨node, skipPt CF, pin, w, P, rs ++ R⟩ rfl hp hc hn0 hn1 hnd hok ⟨[], 0, 0, true⟩
    ⟨rfl, rfl⟩ rfl (by simp) rs R (by rw [hlen, Nat.min_comm 8 (nV w)]) rfl tab).1 hrec.1
  unfold Red.accepts
  rw [show stratOf ⟨node, skipPt CF, pin, w, P, []⟩ (nV w) (nM w)
      = stratOf ⟨node, skipPt CF, pin, w, P, rs ++ R⟩ (nV w) (nM w) from rfl, hrun]
  exact hfin

end skip

/-! ## The statement's words as an `Arx` program -/

section decode

open Dsig.Compiler
open Dsig.Compiler.Arx (OpsWF)

/-- The register width the words give. -/
def wdOf (w : UInt64 → UInt64) : Nat := (ArxC.wOf (Wd w)).toNat

/-- A term's shift from its code: tag `code >>> 8` (`0` id, `1` rotr, `2` shr, `3` shl), amount
`code &&& 255`. -/
def shOf (code : UInt64) : Arx.Sh :=
  let k := (code &&& 255).toNat
  let tg := code >>> 8
  if tg == 0 then .id else if tg == 1 then .rotr k else if tg == 2 then .shr k else .shl k

/-- Term `u` of the `lin` terms: its register and shift. -/
def termAt (w : UInt64 → UInt64) (u : Nat) : Nat × Arx.Sh :=
  ((ArxC.termReg (Wd w) (UInt64.ofNat u)).toNat, shOf (ArxC.termCode (Wd w) (UInt64.ofNat u)))

/-- Op `o` of the words: tags `0 .. 10` as `ArxC`'s module doc lists them (`6`, and any tag
`wordsOk` refuses, read as `copy`). -/
def opAt (w : UInt64 → UInt64) (o : Nat) : Arx.Op (wdOf w) :=
  let tg := ArxC.tagOf (Wd w) (UInt64.ofNat o)
  let a := (ArxC.opA (Wd w) (UInt64.ofNat o)).toNat
  let b := (ArxC.opB (Wd w) (UInt64.ofNat o)).toNat
  let c := (ArxC.opC (Wd w) (UInt64.ofNat o)).toNat
  if tg == 0 then .add a b
  else if tg == 1 then .addc a (BitVec.ofNat _ b)
  else if tg == 2 then .lin (BitVec.ofNat _ a) ((List.range c).map fun u => termAt w (b + u))
  else if tg == 3 then .andx a b c
  else if tg == 4 then .mul a b
  else if tg == 5 then .mulhi a b
  else if tg == 7 then .sub a b
  else if tg == 8 then .ltu a b
  else if tg == 9 then .andc a (BitVec.ofNat _ b)
  else if tg == 10 then .sar a b
  else .copy a

/-- **The program the statement's words write** (`ArxProgram`'s fields, `ArxC`'s word layout). -/
def decode (w : UInt64 → UInt64) : Arx.Prog (wdOf w) :=
  ⟨(ArxC.nIn (Wd w)).toNat, (List.range (ArxC.nOps (Wd w)).toNat).map (opAt w),
    (List.range (ArxC.nOut (Wd w)).toNat).map fun q => (ArxC.outReg (Wd w) (UInt64.ofNat q)).toNat⟩

theorem opsWF_range {v : Nat} (f : Nat → Arx.Op v) : ∀ (N n : Nat),
    (∀ o, o < N → (f o).WF (n + o)) → OpsWF n ((List.range N).map f)
  | 0, _, _ => trivial
  | N + 1, n, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨by simpa using h 0 (by omega), opsWF_range (f ∘ Nat.succ) N (n + 1) fun o ho => ?_⟩
    have := h (o + 1) (by omega)
    rwa [show n + (o + 1) = n + 1 + o by omega] at this

theorem regOk_nat (w : UInt64 → UInt64) (o : Nat) (ho : o < 2 ^ 24) (hn : (ArxC.nIn (Wd w)).toNat < 2 ^ 24)
    (r : UInt64) (h : ArxC.regOk (Wd w) (UInt64.ofNat o) r = true) : r.toNat < (ArxC.nIn (Wd w)).toNat + o := by
  unfold ArxC.regOk at h
  have := UInt64.lt_iff_toNat_lt.1 (of_decide_eq_true h)
  rwa [u_add (by rw [u_ofNat (by omega)]; omega), u_ofNat (by omega)] at this

theorem lin_wf (w : UInt64 → UInt64) (o : Nat) (ho : o < 2 ^ 24) (hn : (ArxC.nIn (Wd w)).toNat < 2 ^ 24)
    (hT : (ArxC.nTerms (Wd w)).toNat < 2 ^ 24)
    (h : (ArxC.opA (Wd w) (UInt64.ofNat o) &&& ArxC.maskW (Wd w) == ArxC.opA (Wd w) (UInt64.ofNat o) &&
      decide (ArxC.opB (Wd w) (UInt64.ofNat o) ≤ ArxC.nTerms (Wd w)) &&
      decide (ArxC.opC (Wd w) (UInt64.ofNat o) ≤ ArxC.nTerms (Wd w) - ArxC.opB (Wd w) (UInt64.ofNat o)) &&
      ArxC.allW (ArxC.opC (Wd w) (UInt64.ofNat o)) fun u =>
        ArxC.regOk (Wd w) (UInt64.ofNat o) (ArxC.termReg (Wd w) (ArxC.opB (Wd w) (UInt64.ofNat o) + u)) &&
          decide (ArxC.termCode (Wd w) (ArxC.opB (Wd w) (UInt64.ofNat o) + u) >>> 8 ≤ 3) &&
          (if ArxC.termCode (Wd w) (ArxC.opB (Wd w) (UInt64.ofNat o) + u) >>> 8 = 0
            then ArxC.termCode (Wd w) (ArxC.opB (Wd w) (UInt64.ofNat o) + u) &&& 255 == 0
            else decide (ArxC.termCode (Wd w) (ArxC.opB (Wd w) (UInt64.ofNat o) + u) &&& 255 < ArxC.wOf (Wd w)))) = true) :
    ∀ t ∈ (List.range (ArxC.opC (Wd w) (UInt64.ofNat o)).toNat).map
        (fun u => termAt w ((ArxC.opB (Wd w) (UInt64.ofNat o)).toNat + u)),
      t.1 < (ArxC.nIn (Wd w)).toNat + o ∧ t.2.below (wdOf w) = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, hb⟩, hc⟩, hall⟩ := h
  have hb' := UInt64.le_iff_toNat_le.1 hb
  have hc' := UInt64.le_iff_toNat_le.1 hc
  rw [UInt64.toNat_sub_of_le _ _ hb] at hc'
  intro t ht
  simp only [List.mem_map, List.mem_range] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hk := allW_true _ _ hall u hu
  have hbu : ArxC.opB (Wd w) (UInt64.ofNat o) + UInt64.ofNat u
      = UInt64.ofNat ((ArxC.opB (Wd w) (UInt64.ofNat o)).toNat + u) := by
    apply UInt64.toNat_inj.1
    rw [u_add (by rw [u_ofNat (by omega)]; omega), u_ofNat (by omega), u_ofNat (by omega)]
  rw [hbu] at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨hr, h3⟩, hkk⟩ := hk
  refine ⟨regOk_nat w o ho hn _ hr, ?_⟩
  unfold termAt shOf
  generalize ArxC.termCode (Wd w) (UInt64.ofNat ((ArxC.opB (Wd w) (UInt64.ofNat o)).toNat + u)) = code at h3 hkk ⊢
  simp only []
  by_cases g0 : code >>> 8 = 0
  · simp [g0, Arx.Sh.below]
  · simp only [g0, ↓reduceIte, decide_eq_true_eq] at hkk ⊢
    have hk' := UInt64.lt_iff_toNat_lt.1 hkk
    repeat' split
    all_goals (simp only [Arx.Sh.below, wdOf]; try exact decide_eq_true hk')

/-- **What the compiled `wordsOk` gives about the program**: the width is 32 or 64, and the
decoded program is well formed (`Arx.Prog.WF`: every op reads earlier registers, every shift is
below the width, every output is a register), with the counts the words state. -/
theorem wordsOk_sound (w : UInt64 → UInt64) (hok : ArxC.wordsOk (Wd w) = true) :
    (wdOf w = 32 ∨ wdOf w = 64) ∧ (decode w).WF ∧ (decode w).inputs = (ArxC.nIn (Wd w)).toNat ∧
      (decode w).ops.length = (ArxC.nOps (Wd w)).toNat ∧
      (decode w).outputs.length = (ArxC.nOut (Wd w)).toNat := by
  have hok' := hok
  simp only [ArxC.wordsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc, Bool.or_eq_true] at hok'
  obtain ⟨hw, hn, hN, _, hT, _, _, _, _, _, _, _, hops, houts, _, _, _⟩ := hok'
  have hn' : (ArxC.nIn (Wd w)).toNat < 2 ^ 24 := by simpa using UInt64.lt_iff_toNat_lt.1 hn
  have hN' : (ArxC.nOps (Wd w)).toNat < 2 ^ 24 := by simpa using UInt64.lt_iff_toNat_lt.1 hN
  have hT' : (ArxC.nTerms (Wd w)).toNat < 2 ^ 24 := by simpa using UInt64.lt_iff_toNat_lt.1 hT
  refine ⟨?_, ⟨opsWF_range _ _ _ fun o ho => ?_, ?_⟩, rfl, by simp [decode], by simp [decode]⟩
  · unfold wdOf
    rcases hw with h | h
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  · have h := allW_true _ _ hops o ho
    have rk := regOk_nat w o (by omega) hn'
    unfold ArxC.opOk at h
    unfold opAt
    simp only [] at h ⊢
    have hlin := lin_wf w o (by omega) hn' hT'
    generalize ArxC.tagOf (Wd w) (UInt64.ofNat o) = tg at h ⊢
    by_cases t0 : tg = 0
    · subst t0; simp only [Bool.and_eq_true, beq_self_eq_true, ite_true] at h ⊢; exact ⟨rk _ h.1, rk _ h.2⟩
    by_cases t1 : tg = 1
    · subst t1; simp only [Bool.and_eq_true, beq_self_eq_true, ↓reduceIte, t0, beq_iff_eq] at h ⊢; exact rk _ h.1
    by_cases t2 : tg = 2
    · subst t2; simp only [beq_self_eq_true, ↓reduceIte, t0, t1, beq_iff_eq] at h ⊢; exact hlin h
    by_cases t3 : tg = 3
    · subst t3; simp only [Bool.and_eq_true, beq_self_eq_true, ↓reduceIte, t0, t1, t2, beq_iff_eq] at h ⊢
      exact ⟨rk _ h.1.1, rk _ h.1.2, rk _ h.2⟩
    by_cases t4 : tg = 4
    · subst t4; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_self_eq_true, ↓reduceIte, t0, t1, t2, t3, beq_iff_eq,
        true_or] at h ⊢
      exact ⟨rk _ h.1.2, rk _ h.2⟩
    by_cases t5 : tg = 5
    · subst t5; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_self_eq_true, ↓reduceIte, t0, t1, t2, t3, t4, beq_iff_eq,
        or_true] at h ⊢
      exact ⟨rk _ h.1.2, rk _ h.2⟩
    by_cases t7 : tg = 7
    · subst t7; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_self_eq_true, ↓reduceIte, t0, t1, t2, t3, t4, t5,
        beq_iff_eq, true_or, or_false] at h ⊢
      exact ⟨rk _ h.1, rk _ h.2⟩
    by_cases t8 : tg = 8
    · subst t8; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_self_eq_true, ↓reduceIte, t0, t1, t2, t3, t4, t5, t7,
        beq_iff_eq, or_true, or_false] at h ⊢
      exact ⟨rk _ h.1, rk _ h.2⟩
    by_cases t9 : tg = 9
    · subst t9; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_self_eq_true, ↓reduceIte, t0, t1, t2, t3, t4, t5, t7,
        t8, beq_iff_eq, or_self, ↓reduceIte] at h ⊢
      exact rk _ h.1
    by_cases t10 : tg = 10
    · subst t10; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_self_eq_true, ↓reduceIte, t0, t1, t2, t3, t4, t5, t7,
        t8, t9, beq_iff_eq, or_self, ↓reduceIte, decide_eq_true_eq] at h ⊢
      exact ⟨rk _ h.1, by unfold wdOf; exact UInt64.lt_iff_toNat_lt.1 h.2⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, t0, t1, t2, t3, t4, t5, t7, t8, t9, t10, beq_iff_eq, or_self,
        ↓reduceIte] at h ⊢
      exact rk _ h.2
  · intro q hq
    simp only [decode, List.mem_map, List.mem_range] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    have h := allW_true _ _ houts q hq
    have := UInt64.lt_iff_toNat_lt.1 (of_decide_eq_true h)
    rw [u_add (by omega)] at this
    simp only [decode, List.length_map, List.length_range]
    omega

end decode

#assert_std_axioms foldl_and allW_true clog2_le words_facts range_getD vec_eq check_eq head_tau head_alpha head_msg
  head_lam qlam_gen top_rounds rounds_chal points_eq outer_eq loop_ok ok_linSegs ok_opRegs ok_regsFrom_k receive_ok
  pre_cons foldl_onePlus_pre onePlusProd_pre tauL_eq ptsL_eq finAt_eq outerVal_eq outer_model receive_sound
  opsWF_range regOk_nat lin_wf wordsOk_sound

end Dsig.Verifier.ArxCModel
