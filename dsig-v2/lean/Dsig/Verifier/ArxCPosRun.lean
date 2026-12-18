import Dsig.Verifier.ArxCSlotsRun
import Dsig.Verifier.ArxCPos

/-! # The compiled positions phase runs `ArxCPos.posRed`

`Dsig.Verifier.ArxC.receive` after `outer`, at the model instance of
`Dsig.Verifier.ArxCSound` over `E`:

* `quadRounds_eq`: a run of compiled degree-two rounds pushes the claim and, per round, the
  message's two values, the challenge and the next claim (`ArxCRun.cl` with `K = 2`), the copy of
  `ArxCRun.cubicRounds_eq` with `ArxCSound.nodeNext_quad`.
* `sideTabs_eq`, `sideTabs_tw`: the side tables `sideTabs` pushes, `base(j, b)` the bit
  weights `Σ_h eq(e, h) bw_(64 j + h w + b)` and the four sides times `base`.
-/

namespace Dsig.Verifier.ArxCPosRun

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.ArxCSound Dsig.Verifier.ArxCRun Dsig.Verifier.ArxCModel Dsig.Verifier.ArxCSlots
  Dsig.Verifier.ArxCSlotsRun
open Dsig.Verifier.ArxCLag (getD_cur getD_old)
open Dsig.Compiler.ArxSkipSound (E)

set_option autoImplicit false

/-! ## Rounds of degree two -/

section quad

variable {F : Type} [LawfulField F] {env : Env F}

theorem getD_last3 (X : List F) (a b e : F) (hN : X.length + 3 < 2 ^ 64) (k : Nat) (hk : 1 ≤ k ∧ k ≤ 3) :
    (X ++ [a, b, e]).getD (UInt64.ofNat (X.length + 3) - UInt64.ofNat k).toNat zero = [a, b, e].getD (3 - k) zero := by
  rw [len_sub _ _ (by omega) (by omega), show X.length + 3 - k = X.length + (3 - k) by omega, getD_mid]

/-- **A run of compiled degree-two rounds.** With the inverse denominators of the nodes `0 .. 2`
at `dn .. dn + 2` (`denTab`'s first entries), `quadRounds` pushes the claim and, per round, the
message's two values, the challenge and the next claim `cl` (`K = 2`). -/
theorem quadRounds_eq (t : Tok env) (dn : UInt64) (claim : F) (V tag : UInt64)
    (hdn : dn.toNat + 3 ≤ t.s.length)
    (hd : ∀ i, i < 3 → t.s.getD (dn.toNat + i) zero = denInv env.node 3 i)
    (hL : t.s.length + 1 + 4 * V.toNat < 2 ^ 64) :
    ArxC.quadRounds (H := Model env) t dn claim V tag =
      (⟨t.s ++ claim :: (List.range V.toNat).flatMap (blk env 2 t.d t.n claim), t.d + V.toNat, t.n + V.toNat,
        t.ok⟩ : St F) := by
  unfold ArxC.quadRounds
  refine loop_inv _ _ _ (fun m => (⟨t.s ++ claim :: (List.range m).flatMap (blk env 2 t.d t.n claim), t.d + m,
    t.n + m, t.ok⟩ : St F)) (by simp) fun m hm => ?_
  obtain ⟨pre, hpre⟩ := rounds_last (env := env) 2 t.d t.n claim m
  have hflat := flatMap_length (blk env 2 t.d t.n claim) 4 (fun j => blk_length 2 t.d t.n claim j) m
  have hXl : (t.s ++ claim :: (List.range m).flatMap (blk env 2 t.d t.n claim)).length = t.s.length + 1 + 4 * m := by
    simp only [List.length_append, List.length_cons, hflat]; omega
  have htop := top_eq (env := env) ⟨t.s ++ claim :: (List.range m).flatMap (blk env 2 t.d t.n claim), t.d + m,
    t.n + m, t.ok⟩ (t.s ++ pre) (cl env 2 t.d t.n claim m) (by simp [hpre]) (by rw [hXl]; omega)
  simp only []
  rw [htop]
  simp only [recv_def, draw_def, push_def, len_def, get_def, UInt64.reduceToNat]
  have hmsg : (List.range 2).map (fun i => (env.P (env.ch.take (t.d + m)) (t.n + m)).getD i zero)
      = msgK env 2 (t.d + m) (t.n + m) := rfl
  have hm2 : msgK env 2 (t.d + m) (t.n + m) = [(env.P (env.ch.take (t.d + m)) (t.n + m)).getD 0 zero,
      (env.P (env.ch.take (t.d + m)) (t.n + m)).getD 1 zero] := rfl
  rw [hmsg]
  have hXd : ∀ i, i < 3 → (t.s ++ claim :: (List.range m).flatMap (blk env 2 t.d t.n claim)).getD (dn.toNat + i) zero
      = denInv env.node 3 i := fun i hi => by rw [getD_old _ _ _ (by omega)]; exact hd i hi
  simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, cons_app]
  rw [show blk env 2 t.d t.n claim m = msgK env 2 (t.d + m) (t.n + m) ++ [env.ch.getD (t.d + m) zero,
      Twist.nodeNext env.node (cl env 2 t.d t.n claim m) (msgK env 2 (t.d + m) (t.n + m)) (env.ch.getD (t.d + m) zero)]
      from rfl, hm2]
  revert hXd hXl
  generalize t.s ++ claim :: (List.range m).flatMap (blk env 2 t.d t.n claim) = X
  generalize (env.P (List.take (t.d + m) env.ch) (t.n + m)).getD 0 zero = a
  generalize (env.P (List.take (t.d + m) env.ch) (t.n + m)).getD 1 zero = b
  generalize env.ch.getD (t.d + m) zero = e
  intro hXl hXd
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hl : (X ++ [a, b, e]).length = X.length + 3 := by simp
  have hN : X.length + 3 < 2 ^ 64 := by omega
  rw [hl, show (3 : UInt64) = UInt64.ofNat 3 from rfl, show (2 : UInt64) = UInt64.ofNat 2 from rfl,
    show (1 : UInt64) = UInt64.ofNat 1 from rfl,
    getD_last3 X a b e hN 3 (by omega), getD_last3 X a b e hN 2 (by omega), getD_last3 X a b e hN 1 (by omega),
    show UInt64.ofNat 3 = (3 : UInt64) from rfl]
  rw [zero_def, nodeNext_quad (env := env) ⟨X ++ [a, b, e], t.d + m + 1, t.n + m + 1, t.ok⟩ dn _ _ _ _
    (by omega) (fun i hi => by
      show (X ++ [a, b, e]).getD (dn.toNat + i) zero = _
      rw [getD_old _ _ _ (by omega)]; exact hXd i hi)]
  simp only [St.mk.injEq, Nat.add_assoc, and_self, and_true]
  rfl

end quad

/-! ## The side tables -/

section sides

variable (env : Env E)

/-- The width and the half variable of an accepted statement as numbers. -/
abbrev W : Nat := wdOf env.w
abbrev HV : Nat := (ArxC.hvOf (Wd env.w)).toNat

/-- Entry `i < 2w` of `sideTabs`' bit weights on the list `s`: `base(i / w, i % w) =
Σ_{h < 2^hv} eq(e, h) s_(bw + 64 (i / w) + h w + i % w)`, `e` the `he` entries from `eb`. -/
def baseV (s : List E) (bw eb he : Nat) (i : Nat) : E :=
  sumTo (fun h => mul (eqTab (vec s eb he) h) (s.getD (bw + 64 * (i / W env) + h * W env + i % W env) zero)) (2 ^ HV env)

theorem wHV (hok : ArxC.wordsOk (Wd env.w) = true) :
    (ArxC.wOf (Wd env.w) = 32 ∧ HV env = 1) ∨ (ArxC.wOf (Wd env.w) = 64 ∧ HV env = 0) := by
  rcases (wfacts env.w hok).2.2.2.2.1 with h | h
  · left; exact ⟨h, by simp [HV, ArxC.hvOf, h]⟩
  · right; exact ⟨h, by simp [HV, ArxC.hvOf, h]⟩

/-- **`sideTabs` pushes the bit weights `baseV` and the four sides times them.** -/
theorem sideTabs_eq (hok : ArxC.wordsOk (Wd env.w) = true) (t : Tok env) (bw g eb he : UInt64)
    (hlen : t.s.length < 2 ^ 40) (hbw : bw.toNat + 128 ≤ t.s.length) (hg : g.toNat < t.s.length)
    (heb : eb.toNat + he.toNat ≤ t.s.length) :
    ArxC.sideTabs (H := Model env) t bw g eb he =
      { t with s := t.s ++ (List.range (2 * W env)).map (baseV env t.s bw.toNat eb.toNat he.toNat)
        ++ (List.range (8 * W env)).map (fun i => mul (sideC (t.s.getD g.toNat zero) (i / (2 * W env)))
          (baseV env t.s bw.toNat eb.toNat he.toNat (i % (2 * W env)))) } := by
  have hHv : ArxC.hvOf (Wd env.w) = if ArxC.wOf (Wd env.w) == 32 then 1 else 0 := rfl
  have hW : (ArxC.wOf (Model env) = 32 ∧ W env = 32 ∧ HV env = 1) ∨
      (ArxC.wOf (Model env) = 64 ∧ W env = 64 ∧ HV env = 0) := by
    rcases (wfacts env.w hok).2.2.2.2.1 with h1 | h1
    · left; exact ⟨h1, by simp [W, wdOf, h1], by simp [HV, hHv, h1]⟩
    · right; exact ⟨h1, by simp [W, wdOf, h1], by simp [HV, hHv, h1]⟩
  have h1s : (1 <<< ArxC.hvOf (Model env)).toNat = 2 ^ HV env := one_shl _ (by
    show (ArxC.hvOf (Wd env.w)).toNat < 64
    rw [hHv]; split <;> simp)
  have h2w : (2 * ArxC.wOf (Model env)).toNat = 2 * W env := by
    rcases hW with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> rw [a, b] <;> rfl
  have h8w : (8 * ArxC.wOf (Model env)).toNat = 8 * W env := by
    rcases hW with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> rw [a, b] <;> rfl
  unfold ArxC.sideTabs
  dsimp only
  rw [pushAll_eq t _ _ (baseV env t.s bw.toNat eb.toNat he.toNat) (fun k hk => ?base), h2w]
  case base =>
    rw [h2w] at hk
    unfold baseV
    rw [sum_eq, h1s]
    refine sumTo_congr _ fun h hh => ?_
    simp only [mul_def, get_def]
    show mul (eqTab (vec (t.s ++ (List.range k).map _) eb.toNat he.toNat) (UInt64.ofNat h).toNat) _ = _
    have hh2 : h < 2 := Nat.lt_of_lt_of_le hh (by rcases hW with ⟨_, _, c⟩ | ⟨_, _, c⟩ <;> rw [c] <;> decide)
    rw [vec_prefix _ _ _ _ heb, u_ofNat (by omega)]
    congr 1
    have hidx : (bw + 64 * (UInt64.ofNat k / ArxC.wOf (Model env)) + UInt64.ofNat h * ArxC.wOf (Model env)
        + UInt64.ofNat k % ArxC.wOf (Model env)).toNat = bw.toNat + 64 * (k / W env) + h * W env + k % W env ∧
        bw.toNat + 64 * (k / W env) + h * W env + k % W env < t.s.length := by
      rcases hW with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
      · rw [a, b]
        rw [b] at hk
        rw [c] at hh
        simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_ofNat',
          UInt64.reduceToNat, Nat.reducePow, Nat.reduceMod] at hh ⊢
        omega
    rw [hidx.1, getD_left _ _ _ hidx.2]
  rw [pushAll_eq _ _ _ (fun i => mul (sideC (t.s.getD g.toNat zero) (i / (2 * W env)))
    (baseV env t.s bw.toNat eb.toNat he.toNat (i % (2 * W env)))) (fun k hk => ?side), h8w]
  case side =>
  rw [h8w] at hk
  simp only [mul_def, get_def, len_def]
  have hm : (UInt64.ofNat t.s.length + UInt64.ofNat k % (2 * ArxC.wOf (Model env))).toNat = t.s.length + k % (2 * W env) ∧
      (UInt64.ofNat k / (2 * ArxC.wOf (Model env))).toNat = k / (2 * W env) ∧ k / (2 * W env) < 4 := by
    rcases hW with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;>
    · rw [a, b]
      rw [b] at hk
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_div, UInt64.toNat_ofNat',
        UInt64.reduceToNat, Nat.reducePow, Nat.reduceMod, UInt64.reduceMul]
      omega
  have hb2 : k % (2 * W env) < 2 * W env := Nat.mod_lt _ (by rcases hW with ⟨_, b, _⟩ | ⟨_, b, _⟩ <;> rw [b] <;> decide)
  rw [hm.1, List.append_assoc, getD_mid, getD_left ((List.range (2 * W env)).map (baseV env t.s bw.toNat eb.toNat he.toNat))
    _ _ (by simp only [List.length_map, List.length_range]; omega), getD_range_map _ _ _ hb2]
  rw [getD_left _ _ _ hg]
  congr 1
  unfold sideC
  rcases (show k / (2 * W env) = 0 ∨ k / (2 * W env) = 1 ∨ k / (2 * W env) = 2 ∨ k / (2 * W env) = 3 by omega)
    with e | e | e | e <;>
  · simp only [beq_iff_eq, ← UInt64.toNat_inj, hm.2.1, e, UInt64.reduceToNat] <;> simp

end sides

end Dsig.Verifier.ArxCPosRun
