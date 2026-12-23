-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SamasikaBook.Window
import PanZk.Zkvm.Samasika.VrfThreshold

/-!
# Whether a VRF output wins, in words

`winM` requires that a word is below `thresholdValue stake total`. The number of parts `q` is advice, held to the division it is of;
each of its eight digits picks an entry of `missTable`, and the entries are multiplied high word by high word. The last comparison
adds the product to the word, so nothing is ever taken from a smaller number.
-/

namespace PanZk.Zkvm.Samasika.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (mulW wp_mulW restM restM_bwp low high)

set_option autoImplicit false

/-! ## The programs -/

def constsM : List Word → SemM (List (W .u64))
  | [] => pure []
  | c :: l => do
    let x ← constW c
    let xs ← constsM l
    pure (x :: xs)

/-- The upper `m` of `2 m` words when bit `j` of `q` is set, the lower otherwise. -/
def halfM (q : W .u64) (j m : Nat) (xs : List (W .u64)) : SemM (List (W .u64)) := do
  let e ← shrW q (UInt8.ofNat j)
  let c ← bit0W e
  muxL c (xs.drop m) (xs.take m)

def entries (j : Nat) : List Word := (List.range 16).map fun d => BitVec.ofNat 64 (missEntry j d)

/-- The entry of digit `j` of `q`. -/
def entryM (q zero : W .u64) (j : Nat) : SemM (W .u64) := do
  let x₀ ← constsM (entries j)
  let x₁ ← halfM q (4 * j + 3) 8 x₀
  let x₂ ← halfM q (4 * j + 2) 4 x₁
  let x₃ ← halfM q (4 * j + 1) 2 x₂
  let x₄ ← halfM q (4 * j) 1 x₃
  pure (x₄.getD 0 zero)

/-- `missFold q j`. -/
def missM (q zero : W .u64) : Nat → SemM (W .u64)
  | 0 => entryM q zero 0
  | j + 1 => do
    let p ← missM q zero j
    let e ← entryM q zero (j + 1)
    let x ← mulW p e
    pure x.2

/-- Require `out < thresholdValue stake total`, `q` being the stake's parts of `2^32`. -/
def winM (out stake total q zero one : W .u64) : SemM Unit := do
  let t ← total +w one
  let ok ← neZeroW t
  requireW ok
  let parts ← constW 0x100000000#64
  let _ ← restM q t stake parts t
  let some_ ← neZeroW q
  requireW some_
  let m ← missM q zero 7
  let s ← out +w m
  requireLeW out s
  let top ← constW (BitVec.ofNat 64 (2 ^ 64 - slack))
  requireLtW s top

/-! ## Their rules -/

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem constsM_bwp : ∀ {l : List Word} {n : Nat} {es : ESt},
    SemBWP mem sponge CallOk V g true n es (constsM l) (fun o n' _ => n ≤ n' ∧ (∀ x ∈ o, x.id < n') ∧ nums V o = l.map BitVec.toNat)
  | [], n, es => .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil, rfl⟩
  | c :: l, n, es => by
    unfold constsM
    bstep x h1
    refine constsM_bwp.step ?_
    intro xs _ _ _ ⟨_, hx, hv⟩
    refine .pure fun _ _ _ => ⟨by omega, ?_, ?_⟩
    · intro w m
      rcases List.mem_cons.1 m with rfl | m
      · omega
      · exact hx w m
    · show (V x.id).toNat :: nums V xs = _
      rw [hv, h1]; rfl

theorem halfM_bwp {q : W .u64} {j m : Nat} {xs : List (W .u64)} (hj : j < 64) (hq : q.id < n) (hx : ∀ x ∈ xs, x.id < n)
    (len : xs.length = 2 * m) :
    SemBWP mem sponge CallOk V g true n es (halfM q j m xs) (fun o n' _ => n ≤ n' ∧ (∀ x ∈ o, x.id < n') ∧
      nums V o = ((nums V xs).drop ((V q.id).toNat / 2 ^ j % 2 * m)).take m) := by
  unfold halfM
  bstep e h1
  bstep c h2
  refine (muxL_bwp (by simp [len]; omega) (by wlt) (fun x k => ?_) fun x k => ?_).weaken ?_
  · have := hx x (List.mem_of_mem_drop k); omega
  · have := hx x (List.mem_of_mem_take k); omega
  intro o _ _ _ ⟨_, ho, hv⟩
  refine ⟨by omega, ho, ?_⟩
  have u : (UInt8.ofNat j).toNat = j := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have b : (V c.id).getLsbD 0 = decide ((V q.id).toNat / 2 ^ j % 2 = 1) := by
    rw [h2, maskOf_getLsbD_zero, h1, u, BitVec.getLsbD, Nat.testBit_zero, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have ln : (nums V xs).length = 2 * m := by simp [nums, len]
  rw [hv, b]
  by_cases t : (V q.id).toNat / 2 ^ j % 2 = 1
  · rw [ite_eq_left (by simpa using t), t, Nat.one_mul, List.take_of_length_le (by rw [List.length_drop, ln]; omega), nums, nums, List.map_drop]
  · rw [ite_eq_right (by simpa using t), show (V q.id).toNat / 2 ^ j % 2 = 0 by omega, Nat.zero_mul, List.drop_zero, nums, nums, List.map_take]

theorem getD_part (l : List Nat) (a m i : Nat) (h : i < m) : ((l.drop a).take m).getD i 0 = l.getD (a + i) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true, List.getElem?_drop]

theorem missEntry_lt : ∀ j < 8, ∀ d < 16, missEntry j d < 18446744073709551616 := by decide +kernel

theorem entryM_bwp {q zero : W .u64} {j : Nat} (hj : j < 8) (hq : q.id < n) (hz : zero.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (entryM q zero j) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      (V o.id).toNat = missEntry j (digit (V q.id).toNat j)) := by
  unfold entryM
  refine constsM_bwp.step ?_
  intro x₀ _ _ _ ⟨_, h₀, v₀⟩
  have l₀ : (nums V x₀).length = 16 := by rw [v₀]; simp [entries]
  refine (halfM_bwp (by omega) (by omega) h₀ (by simpa [nums] using l₀)).step ?_
  intro x₁ _ _ _ ⟨_, h₁, v₁⟩
  have l₁ : (nums V x₁).length = 8 := by rw [v₁, List.length_take, List.length_drop, l₀]; omega
  refine (halfM_bwp (by omega) (by omega) h₁ (by simpa [nums] using l₁)).step ?_
  intro x₂ _ _ _ ⟨_, h₂, v₂⟩
  have l₂ : (nums V x₂).length = 4 := by rw [v₂, List.length_take, List.length_drop, l₁]; omega
  refine (halfM_bwp (by omega) (by omega) h₂ (by simpa [nums] using l₂)).step ?_
  intro x₃ _ _ _ ⟨_, h₃, v₃⟩
  have l₃ : (nums V x₃).length = 2 := by rw [v₃, List.length_take, List.length_drop, l₂]; omega
  refine (halfM_bwp (by omega) (by omega) h₃ (by simpa [nums] using l₃)).step ?_
  intro x₄ _ _ _ ⟨_, h₄, v₄⟩
  refine .pure fun _ _ _ => ⟨by omega, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD]
    cases e : x₄[0]? with
    | none => show zero.id < _; omega
    | some x => exact h₄ x (List.mem_of_getElem? e)
  have val : (V (x₄.getD 0 zero).id).toNat = (nums V x₄).getD 0 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, nums, List.getElem?_map]
    cases x₄[0]? with
    | none => simp [z]
    | some x => rfl
  rw [val, v₄, getD_part _ _ _ _ (by decide), v₃, getD_part _ _ _ _ (by omega), v₂, getD_part _ _ _ _ (by omega), v₁,
    getD_part _ _ _ _ (by omega), v₀]
  have dg : (V q.id).toNat / 2 ^ (4 * j + 3) % 2 * 8 + ((V q.id).toNat / 2 ^ (4 * j + 2) % 2 * 4 +
      ((V q.id).toNat / 2 ^ (4 * j + 1) % 2 * 2 + ((V q.id).toNat / 2 ^ (4 * j) % 2 * 1 + 0))) = digit (V q.id).toNat j := by
    unfold digit
    rw [show 16 ^ j = 2 ^ (4 * j) by rw [Nat.pow_mul], Nat.pow_add, Nat.pow_add, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    generalize (V q.id).toNat / 2 ^ (4 * j) = y
    omega
  rw [dg]
  have dl : digit (V q.id).toNat j < 16 := Nat.mod_lt _ (by decide)
  generalize digit (V q.id).toNat j = d at dl ⊢
  simp only [entries, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range dl, Option.map_some, Option.getD_some,
    Function.comp_apply]
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (missEntry_lt j hj d dl)

theorem missM_bwp {q zero : W .u64} : ∀ {j : Nat} {n : Nat} {es : ESt}, j < 8 → q.id < n → zero.id < n → V zero.id = 0#64 →
    SemBWP mem sponge CallOk V g true n es (missM q zero j) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ (V o.id).toNat = missFold (V q.id).toNat j)
  | 0, n, es, hj, hq, hz, z => entryM_bwp hj hq hz z
  | j + 1, n, es, hj, hq, hz, z => by
    unfold missM
    refine (missM_bwp (j := j) (by omega) hq hz z).step ?_
    intro p _ _ _ ⟨_, _, h1⟩
    refine (entryM_bwp hj (by omega) (by omega) z).step ?_
    intro e _ _ _ ⟨_, _, h2⟩
    refine (SemBWP.of_semWP (wp_mulW (by omega) (by omega))).step ?_
    intro x _ _ _ ⟨_, ⟨_, _⟩, _, h3⟩
    refine .pure fun _ _ _ => ⟨by omega, by omega, ?_⟩
    have a := (V p.id).isLt
    have b := (V e.id).isLt
    rw [h3, high, BitVec.toNat_ofNat, Nat.mod_eq_of_lt, h1, h2]
    · rfl
    · exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' a b)

/-- **A word that passes wins.** -/
theorem winM_bwp {out stake total q zero one : W .u64} (ho : out.id < n) (hs : stake.id < n) (ht : total.id < n) (hq : q.id < n)
    (hz : zero.id < n) (h1 : one.id < n) (z : V zero.id = 0#64) (o : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g true n es (winM out stake total q zero one) (fun _ n' _ => n ≤ n' ∧
      (V out.id).toNat < thresholdValue (V stake.id).toNat (V total.id).toNat) := by
  unfold winM
  bstep t e1
  bstep ok e2
  bstep u e3
  bstep parts e4
  bfrag restM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) with r e5
  bstep some_ e6
  bstep u e7
  bfrag missM_bwp (by decide) (by wlt) (by wlt) z with m e8
  bstep s e9
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, e10⟩
  have e10 := e10 rfl
  bstep top e11
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, e12⟩
  have e12 := e12 rfl
  refine ⟨by omega, ?_⟩
  have t₁ : (V t.id).toNat = (V total.id).toNat + 1 := by
    rw [e2, maskOf_getLsbD_zero] at e3
    have ne : V t.id ≠ 0#64 := of_decide_eq_true e3
    rw [e1, o] at ne ⊢
    have := (V total.id).isLt
    have : (V total.id + 1#64).toNat ≠ 0 := fun e => ne (BitVec.eq_of_toNat_eq e)
    rw [BitVec.toNat_add] at this ⊢
    change ((V total.id).toNat + 1) % 18446744073709551616 ≠ 0 at this
    change ((V total.id).toNat + 1) % 18446744073709551616 = _
    omega
  have q₁ : (V q.id).toNat = units (V stake.id).toNat (V total.id).toNat := by
    obtain ⟨r, a, b⟩ := e5
    rw [e4, t₁] at a
    rw [t₁] at b
    unfold units
    have a : (V q.id).toNat * ((V total.id).toNat + 1) + r = (V stake.id).toNat * 2 ^ 32 := a
    rw [← a, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt b, Nat.add_zero]
  have q₂ : (V q.id).toNat ≠ 0 := by
    rw [e6, maskOf_getLsbD_zero] at e7
    exact fun e => of_decide_eq_true e7 (BitVec.eq_of_toNat_eq e)
  have s₁ : (V s.id).toNat = (V out.id).toNat + (V m.id).toNat := by
    have := (V out.id).isLt; have := (V m.id).isLt
    rw [e9, BitVec.toNat_add] at e10 ⊢
    omega
  have top_ : (V top.id).toNat = 2 ^ 64 - slack := by rw [e11]; rfl
  unfold thresholdValue thresholdOfUnits missWord
  rw [← q₁, ite_eq_right q₂, ← e8]
  omega

end

#assert_std_axioms winM_bwp

end PanZk.Zkvm.Samasika.Book
