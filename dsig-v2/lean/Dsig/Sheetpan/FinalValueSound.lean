import Dsig.Sheetpan.FinalValue
import Dsig.Sheetpan.FiberReading

/-!
# `Dsig.Sheetpan.FinalValueSound`: the last lane holds the final evaluation

`value_sound`: on every table that satisfies `FinalValue.value`, slot 0 of the
last fold lane is `BinPcsVerify.finalEvalOf` of the 512 coefficients at the
nine coins.
-/

namespace Dsig.Sheetpan.FinalValueSound

open Lean.Grind
open Dsig.BinField Dsig.Piop
open Dsig.Spine.BinPcsVerify (finalEvalOf)
open Dsig.Spine.BinPcsVerifyEval (monoSum monoSum_append finalEvalOf_eq_monoSum)
open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.FinalValue
open Dsig.Sheetpan.Forest (P lin)
open Dsig.Sheetpan.FibersSound

set_option autoImplicit false

attribute [local instance] instE

/-- The `2 ^ k` symbols that fold to symbol `n` after `k` coins. -/
def block (L : Nat → E) (k n : Nat) : List E := (List.range (2 ^ k)).map fun y => L (2 ^ k * n + y)

theorem block_succ (L : Nat → E) (k n : Nat) : block L (k + 1) n = block L k (2 * n) ++ block L k (2 * n + 1) := by
  simp only [block]
  rw [Nat.pow_succ, Nat.mul_two, List.range_add, List.map_append, List.map_map]
  congr 1 <;> refine List.map_congr_left fun y _ => ?_
  · congr 1; grind
  · simp only [Function.comp_apply]; congr 1; grind

/-- Folding by the coins, the first first, sums the monomials. -/
theorem fold_mono (L : Nat → Nat → E) (r : Nat → E) (m : Nat)
    (h : ∀ k, k < m → ∀ n, n < 2 ^ (m - 1 - k) → L (k + 1) n = L k (2 * n) + r k * L k (2 * n + 1)) :
    ∀ k, k ≤ m → ∀ n, n < 2 ^ (m - k) → L k n = monoSum (block (L 0) k n) ((List.range k).map r)
  | 0, _, n, _ => by
    show _ = (0 : E) + L 0 (2 ^ 0 * n + 0) * (1 : E)
    rw [Nat.pow_zero, Nat.one_mul, Nat.add_zero]; grind
  | k + 1, hk, n, hn => by
    have hp : 2 ^ (m - k) = 2 ^ (m - (k + 1)) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
    rw [h k (by omega) n (by rw [show m - 1 - k = m - (k + 1) by omega]; exact hn),
      fold_mono L r m h k (by omega) (2 * n) (by omega), fold_mono L r m h k (by omega) (2 * n + 1) (by omega),
      block_succ, List.range_succ, List.map_append, List.map_singleton,
      monoSum_append (r k) ((List.range k).map r) _ _ (by simp [block]) (by simp [block])]
    rfl

section
variable {w : Seg} {ps : List Nat}

/-- Symbol `n` after `k` coins, in a region with coefficients from lane `a`
    and folds from lane `b`. -/
def symbol (w : Seg) (a b k n : Nat) : E :=
  if k = 0 then cell reading 3 w (a + n / 8) (n % 8)
  else if k ≤ 6 then cell reading 3 w (b + (lanes - 2 ^ (7 - k)) + n / 8) (n % 8)
  else cell reading 3 w (b + (lanes - 1)) ((if k = 9 then 0 else 2 ^ (9 - k)) + n)
def coinAt (w : Seg) (b k : Nat) : E := cell reading 3 w (b + (lanes + k / 8)) (k % 8)

theorem eval_lane (l : Nat) (slot : Ex) (lane : TLane) :
    Term.eval reading 3 w l (({ slot, lane } : TTerm).inst ps []) =
      cell reading 3 w ((lane.inst ps []).resolve l) (slot.eval ps []) := pow_one' _

/-- **The final evaluation.** -/
theorem value_sound {seg : Nat → Seg} {lv a b first : Nat} (h : (value.piece [lv, a, b, first]).Holds reading seg) :
    cell reading 3 (seg 0) (b + 63) 0 =
        finalEvalOf vars ((List.range 512).map fun n => cell reading 3 (seg 0) (a + n / 8) (n % 8))
          ((List.range vars).map (coinAt (seg 0) b)) ∧
      ∀ k, k < vars → ∀ j, j < 5 → seg 0 (64 * (b + lanes) + k * 8 + j) = seg 0 (first + k * 64 + j) := by
  generalize hps : [lv, a, b, first] = ps at h
  have e1 : (P 1).eval ps [] = a := by subst hps; rfl
  have e2 : (P 2).eval ps [] = b := by subst hps; rfl
  have e3 : (P 3).eval ps [] = first := by subst hps; rfl
  have hl := h.2 (coins.inst ps []) (by simp [value, Tmpl.piece, Many.eval, TItem.inst, Piece.links])
  have hr : ∀ r ∈ rows, (r.inst ps []).Holds reading 3 (seg 0) := fun r hr => by
    have := (h.1 (({ seg := 0, laneVars := P 0, slotVars := 3, tailStart := P 2, tailEnd := some (P 2 + .lit (lanes + 2)), rows := ofList rows } : TRegion).inst ps [])
      (by simp [value, Tmpl.piece, Many.eval, TItem.inst, Piece.regions])).1 (r.inst ps []) (mem_ofList _ _ _ hr)
    exact this
  refine ⟨?_, fun k hk j hj => ?_⟩
  · have ela : ∀ k, (laneAt k).eval ps [] = if k = 0 then a else b + (lanes - 2 ^ (7 - k)) := fun k => by
      simp only [laneAt]; split
      · exact e1
      · show (P 2).eval ps [] + _ = _; rw [e2]; rfl
    have ecoin : ∀ k l, Term.eval reading 3 (seg 0) l ((coin k).inst ps []) = coinAt (seg 0) b k := fun k l => by
      show Term.eval reading 3 (seg 0) l (({ slot := .lit (k % 8), lane := .fixed (P 2 + .lit (lanes + k / 8)) } : TTerm).inst ps []) = _
      rw [eval_lane]
      show cell reading 3 (seg 0) ((P 2).eval ps [] + (lanes + k / 8)) (k % 8) = _
      rw [e2]; rfl
    have step : ∀ k, k < vars → ∀ n, n < 2 ^ (vars - 1 - k) →
        symbol (seg 0) a b (k + 1) n = symbol (seg 0) a b k (2 * n) + coinAt (seg 0) b k * symbol (seg 0) a b k (2 * n + 1) := by
      intro k hk n hn
      rcases show k < 6 ∨ k = 6 ∨ k = 7 ∨ k = 8 by simp only [vars] at hk; omega with hk6 | rfl | rfl | rfl
      · -- Symbol `n` is slot `n % 8` of the `n / 8`-th lane of its layer.
        have h8 : n / 8 < 2 ^ (5 - k) := by
          rw [show vars - 1 - k = (5 - k) + 3 by simp only [vars]; omega, Nat.pow_add] at hn; omega
        have hp : 2 ^ (7 - k) = 2 ^ (6 - k) + 2 ^ (6 - k) := by rw [show 7 - k = 6 - k + 1 by omega, Nat.pow_succ]; omega
        have hq : 2 ^ (6 - k) = 2 ^ (5 - k) + 2 ^ (5 - k) := by rw [show 6 - k = 5 - k + 1 by omega, Nat.pow_succ]; omega
        have hle : 2 ^ (6 - k) ≤ 64 := Nat.pow_le_pow_right (n := 2) (by decide) (show 6 - k ≤ 6 by omega)
        have e' : (laneAt (k + 1)).eval ps [] = b + (64 - 2 ^ (6 - k)) := by
          rw [ela, if_neg (by omega), show 7 - (k + 1) = 6 - k by omega]; rfl
        have r := row_sum (l := b + (64 - 2 ^ (6 - k)) + n / 8) (hr (foldRow k (n / 4 % 2) (n % 4)) (by
          simp only [rows, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
          exact .inl (.inl ⟨k, hk6, n % 4, by omega, n / 4 % 2, by omega, rfl⟩)))
          (by rw [e']; omega) (by rw [e']; show _ < _ + 2 ^ (5 - k); omega)
        have child : ((TLane.child (laneAt k + .lit (n / 4 % 2)) (2 * laneAt (k + 1))).inst ps []).resolve
            (b + (64 - 2 ^ (6 - k)) + n / 8) = (if k = 0 then a else b + (64 - 2 ^ (7 - k))) + 2 * n / 8 := by
          show (((2 * (b + (64 - 2 ^ (6 - k)) + n / 8) : Nat) : Int) + ((((laneAt k).eval ps [] + n / 4 % 2 : Nat) : Int) -
            ((2 * (laneAt (k + 1)).eval ps [] : Nat) : Int))).toNat = _
          rw [e', ela]; split <;> (try simp only [lanes]) <;> omega
        simp only [tsum_cons, tsum_nil, eval_lane, ecoin, child, k0, Ex.eval] at r
        have same : ∀ l, ((TLane.same).inst ps []).resolve l = l := fun _ => rfl
        rw [same] at r
        have s1 : 4 * (n / 4 % 2) + n % 4 = n % 8 := by omega
        have s2 : 2 * (n % 4) = 2 * n % 8 := by omega
        have s3 : 2 * (n % 4) + 1 = (2 * n + 1) % 8 := by omega
        have s4 : (2 * n + 1) / 8 = 2 * n / 8 := by omega
        have out : symbol (seg 0) a b (k + 1) n = cell reading 3 (seg 0) (b + (64 - 2 ^ (6 - k)) + n / 8) (n % 8) := by
          simp only [symbol, Nat.add_one_ne_zero, ite_false, show k + 1 ≤ 6 by omega, ite_true, lanes,
            show 7 - (k + 1) = 6 - k by omega]
        have inp : ∀ m, symbol (seg 0) a b k m =
            cell reading 3 (seg 0) ((if k = 0 then a else b + (64 - 2 ^ (7 - k))) + m / 8) (m % 8) := by
          intro m; simp only [symbol, lanes]; split
          · rfl
          · rw [if_pos (by omega)]
        rw [out, inp, inp, s4, ← s2, ← s3, ← s1]
        have := self_add (cell reading 3 (seg 0) ((if k = 0 then a else b + (64 - 2 ^ (7 - k))) + 2 * n / 8) (2 * (n % 4)))
        grind
      · have hn : n < 4 := hn
        have r := row_sum (l := b + 63) (hr (lastRow 6 (2 * n) (4 + n) true) (by
          simp only [rows, List.mem_append, List.mem_map, List.mem_range]
          exact .inl (.inr ⟨n, hn, rfl⟩)))
          (by show (P 2).eval ps [] + 63 ≤ _; rw [e2]; omega) (by show _ < (P 2).eval ps [] + 63 + 1; rw [e2]; omega)
        have up : ((if true then TLane.shift 0 1 else TLane.same).inst ps []).resolve (b + 63) = b + 62 := by
          show (((b + 63 : Nat) : Int) + (((0 : Nat) : Int) - ((1 : Nat) : Int))).toNat = _; omega
        simp only [tsum_cons, tsum_nil, eval_lane, ecoin, up, k0, Ex.eval] at r
        have same : ∀ l, ((TLane.same).inst ps []).resolve l = l := fun _ => rfl
        rw [same] at r
        have out : symbol (seg 0) a b (6 + 1) n = cell reading 3 (seg 0) (b + 63) (4 + n) := rfl
        have inp : ∀ m, m < 8 → symbol (seg 0) a b 6 m = cell reading 3 (seg 0) (b + 62) m := by
          intro m hm
          show cell reading 3 (seg 0) (b + 62 + m / 8) (m % 8) = _
          rw [Nat.div_eq_of_lt hm, Nat.mod_eq_of_lt hm, Nat.add_zero]
        rw [out, inp _ (by omega), inp _ (by omega)]
        have := self_add (cell reading 3 (seg 0) (b + 62) (2 * n))
        grind
      all_goals
        have same : ∀ l, ((if false then TLane.shift 0 1 else TLane.same).inst ps []).resolve l = l := fun _ => rfl
        have same' : ∀ l, ((TLane.same).inst ps []).resolve l = l := fun _ => rfl
      · have hn : n < 2 := hn
        have r := row_sum (l := b + 63) (hr (lastRow 7 (4 + 2 * n) (2 + n) false) (by
          rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> simp [rows]))
          (by show (P 2).eval ps [] + 63 ≤ _; rw [e2]; omega) (by show _ < (P 2).eval ps [] + 63 + 1; rw [e2]; omega)
        simp only [tsum_cons, tsum_nil, eval_lane, ecoin, same, same', k0, Ex.eval] at r
        have out : symbol (seg 0) a b (7 + 1) n = cell reading 3 (seg 0) (b + 63) (2 + n) := rfl
        have inp : ∀ m, symbol (seg 0) a b 7 m = cell reading 3 (seg 0) (b + 63) (4 + m) := fun _ => rfl
        rw [out, inp, inp, ← Nat.add_assoc]
        have := self_add (cell reading 3 (seg 0) (b + 63) (4 + 2 * n))
        grind
      · have hn : n = 0 := by simpa [vars] using hn
        subst hn
        have r := row_sum (l := b + 63) (hr (lastRow 8 2 0 false) (by simp [rows]))
          (by show (P 2).eval ps [] + 63 ≤ _; rw [e2]; omega) (by show _ < (P 2).eval ps [] + 63 + 1; rw [e2]; omega)
        simp only [tsum_cons, tsum_nil, eval_lane, ecoin, same, same', k0, Ex.eval] at r
        have out : symbol (seg 0) a b (8 + 1) 0 = cell reading 3 (seg 0) (b + 63) 0 := rfl
        have inp : ∀ m, symbol (seg 0) a b 8 m = cell reading 3 (seg 0) (b + 63) (2 + m) := fun _ => rfl
        rw [out, inp, inp]
        have := self_add (cell reading 3 (seg 0) (b + 63) 2)
        grind
    have key := fold_mono (symbol (seg 0) a b) (coinAt (seg 0) b) vars step vars (Nat.le_refl _) 0 (by decide)
    rw [finalEvalOf_eq_monoSum vars _ _ (by simp [vars]) (by simp)]
    have hb : block (symbol (seg 0) a b 0) vars 0 = ((List.range 512).map fun n => cell reading 3 (seg 0) (a + n / 8) (n % 8)).take (2 ^ vars) := by
      rw [List.take_of_length_le (by simp [vars])]
      refine List.map_congr_left fun y _ => ?_
      simp [symbol]
    rw [hb] at key
    rw [← key]; rfl
  · have := hl k hk (j, j) (by
      show (j, j) ∈ (ofList _).eval pairInst _ _
      rw [eval_ofList, List.map_map]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
    have : seg 0 ((P 3).eval ps [] + k * 2 ^ 6 + j) = seg 0 (64 * ((P 2).eval ps [] + lanes) + k * 2 ^ 3 + j) := this
    rw [e2, e3] at this
    exact this.symm

end

#assert_std_axioms value_sound

end Dsig.Sheetpan.FinalValueSound
