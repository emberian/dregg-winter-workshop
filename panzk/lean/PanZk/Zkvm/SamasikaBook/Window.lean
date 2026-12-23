-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.Lane

/-!
# Eleven sub-window counts in three words

`countsOf` reads eleven counts of sixteen bits, newest first, from three words. The fragments unpack them, shift zeros in at the
front, add them up and pack them again; each is proved to do to `countsOf` what its name says to a list of numbers.
-/

namespace PanZk.Zkvm.Samasika.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (add_word sub_word)

set_option autoImplicit false

/-! ## The numbers -/

/-- `k` zeros in at the front of a list, whose length stays. -/
def shiftIn (k : Nat) (l : List Nat) : List Nat := (List.replicate k 0 ++ l).take l.length

theorem shiftIn_length (k : Nat) (l : List Nat) : (shiftIn k l).length = l.length := by simp [shiftIn]

theorem shiftIn_zero (l : List Nat) : shiftIn 0 l = l := by simp [shiftIn]

theorem getElem?_shiftIn (k : Nat) (l : List Nat) (i : Nat) :
    (shiftIn k l)[i]? = if i < l.length then (if i < k then some 0 else l[i - k]?) else none := by
  unfold shiftIn
  rw [List.getElem?_take]
  split
  · rw [List.getElem?_append, List.length_replicate]
    split
    · rw [List.getElem?_replicate]; simp_all
    · rfl
  · rfl

theorem shiftIn_add (a b : Nat) (l : List Nat) : shiftIn a (shiftIn b l) = shiftIn (a + b) l := by
  apply List.ext_getElem?
  intro i
  simp only [getElem?_shiftIn, shiftIn_length]
  by_cases h : i < l.length
  · by_cases ha : i < a
    · simp [h, ha, show i < a + b by omega]
    · by_cases hb : i - a < b
      · simp [h, ha, hb, show i < a + b by omega, show i - a < l.length by omega]
      · simp [h, ha, hb, show ¬ i < a + b by omega, show i - a < l.length by omega, show i - a - b = i - (a + b) by omega]
  · simp [h]

theorem shiftIn_all {k : Nat} {l : List Nat} (h : l.length ≤ k) : shiftIn k l = List.replicate l.length 0 := by
  unfold shiftIn
  rw [List.take_append_of_le_length (by simpa using h), List.take_replicate, Nat.min_eq_left h]

theorem shiftIn_bound {k B : Nat} (hB : 0 < B) {l : List Nat} (h : ∀ x ∈ l, x < B) : ∀ x ∈ shiftIn k l, x < B := by
  intro x hx
  rcases List.mem_append.1 (List.mem_of_mem_take hx) with m | m
  · rw [(List.mem_replicate.1 m).2]; exact hB
  · exact h x m

/-- Count `i` of a word. -/
def lane (w : Word) (i : Nat) : Nat := w.toNat / 2 ^ (16 * i) % 2 ^ 16

/-- The eleven counts of three words, newest first. -/
def countsOf (a b c : Word) : List Nat :=
  [lane a 0, lane a 1, lane a 2, lane a 3, lane b 0, lane b 1, lane b 2, lane b 3, lane c 0, lane c 1, lane c 2]

theorem lane_lt (w : Word) (i : Nat) : lane w i < 65536 := Nat.mod_lt _ (by decide)

theorem countsOf_lt (a b c : Word) : ∀ x ∈ countsOf a b c, x < 65536 := by
  intro x h
  simp only [countsOf, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact lane_lt _ _

/-- Four counts as a word. -/
def pack4 (x y z t : Word) : Word := x + y <<< 16 + (z <<< 32 + t <<< 48)

theorem lanes_pack4 {x y z t : Word} (hx : x.toNat < 65536) (hy : y.toNat < 65536) (hz : z.toNat < 65536) (ht : t.toNat < 65536) :
    lane (pack4 x y z t) 0 = x.toNat ∧ lane (pack4 x y z t) 1 = y.toNat ∧ lane (pack4 x y z t) 2 = z.toNat ∧ lane (pack4 x y z t) 3 = t.toNat := by
  have e : (pack4 x y z t).toNat = x.toNat + y.toNat * 65536 + (z.toNat * 4294967296 + t.toNat * 281474976710656) := by
    unfold pack4
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  unfold lane
  rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Nat.reduceMul, Nat.reducePow] <;> omega

/-! ## The programs -/

/-- Four counts of a word. -/
def lanesM (w : W .u64) (n : Nat) : SemM (List (W .u64)) := do
  match n with
  | 0 => pure []
  | n + 1 =>
    let l ← lanesM w n
    let x ← extractFieldW (16 * n) 16 w
    pure (l ++ [x])

/-- `if c then xs else ys`, element by element. -/
def muxL (c : W .mask) : List (W .u64) → List (W .u64) → SemM (List (W .u64))
  | x :: xs, y :: ys => do
    let z ← muxW c x y
    let l ← muxL c xs ys
    pure (z :: l)
  | _, _ => pure []

/-- Shift `k` zeros in when bit `j` of `d` is set. -/
def stageM (d zero : W .u64) (xs : List (W .u64)) (j : Nat) : SemM (List (W .u64)) := do
  let e ← shrW d (UInt8.ofNat j)
  let c ← bit0W e
  muxL c ((List.replicate (2 ^ j) zero ++ xs).take xs.length) xs

/-- Shift `d` zeros in, for up to sixteen counts. -/
def shiftM (d zero : W .u64) (xs : List (W .u64)) : SemM (List (W .u64)) := do
  let x₀ ← stageM d zero xs 0
  let x₁ ← stageM d zero x₀ 1
  let x₂ ← stageM d zero x₁ 2
  let x₃ ← stageM d zero x₂ 3
  let k ← constW 15#64
  let far ← k <w d
  muxL far (List.replicate xs.length zero) x₃

/-- The sum of `l`, on from `s`. -/
def sumM (s : W .u64) : List (W .u64) → SemM (W .u64)
  | [] => pure s
  | x :: l => do
    let t ← s +w x
    sumM t l

/-- `pack4`. -/
def pack4M (x y z t : W .u64) : SemM (W .u64) := do
  let y' ← shlW y 16
  let z' ← shlW z 32
  let t' ← shlW t 48
  let a ← x +w y'
  let b ← z' +w t'
  a +w b

/-! ## Their rules -/

/-- The numbers of wires. -/
def nums (V : Nat → Word) (l : List (W .u64)) : List Nat := l.map fun w => (V w.id).toNat

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool}

theorem field_lane (w : Word) {i : Nat} (h : i < 4) : (extractField64 (16 * i) 16 w).toNat = lane w i := by
  have m : ∀ x : Nat, x &&& 65535 = x % 65536 := fun x => Nat.and_two_pow_sub_one_eq_mod x 16
  have := w.isLt
  rcases i with _ | _ | _ | _ | i
  · show (w &&& 65535#64).toNat = w.toNat / 1 % 65536
    rw [BitVec.toNat_and, Nat.div_one]; exact m _
  · show (w >>> 16 &&& 65535#64).toNat = w.toNat / 2 ^ 16 % 65536
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact m _
  · show (w >>> 32 &&& 65535#64).toNat = w.toNat / 2 ^ 32 % 65536
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact m _
  · show (w >>> 48).toNat = w.toNat / 2 ^ 48 % 65536
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  · omega

theorem lanesM_bwp {w : W .u64} : ∀ {k n : Nat} {es : ESt}, k ≤ 4 → w.id < n →
    SemBWP mem sponge CallOk V g gVal n es (lanesM w k) (fun o n' _ => n ≤ n' ∧ (∀ x ∈ o, x.id < n') ∧
      nums V o = (List.range k).map (lane (V w.id)))
  | 0, n, es, _, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil, rfl⟩
  | k + 1, n, es, hk, hw => by
    unfold lanesM
    refine (lanesM_bwp (k := k) (by omega) hw).step ?_
    intro l n₁ _ _ ⟨l₁, hl, hv⟩
    refine (SemBWP.of_semWP (wp_extractFieldW (Nat.lt_of_lt_of_le hw l₁) (by omega))).step ?_
    intro x n₂ _ _ ⟨l₂, hx, _, hxv⟩
    refine .pure fun _ _ _ => ⟨by omega, ?_, ?_⟩
    · intro y hy
      rcases List.mem_append.1 hy with m | m
      · exact Nat.lt_of_lt_of_le (hl y m) l₂
      · rw [List.mem_singleton.1 m]; exact hx
    · rw [List.range_succ, List.map_append, ← hv]
      simp only [nums, List.map_append, List.map_cons, List.map_nil, hxv, field_lane _ (show k < 4 by omega)]

theorem muxL_bwp {c : W .mask} : ∀ {xs ys : List (W .u64)} {n : Nat} {es : ESt}, xs.length = ys.length → c.id < n →
    (∀ x ∈ xs, x.id < n) → (∀ y ∈ ys, y.id < n) →
    SemBWP mem sponge CallOk V g gVal n es (muxL c xs ys) (fun o n' _ => n ≤ n' ∧ (∀ x ∈ o, x.id < n') ∧
      nums V o = if (V c.id).getLsbD 0 then nums V xs else nums V ys)
  | [], [], n, es, _, _, _, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil, by simp [nums]⟩
  | x :: xs, y :: ys, n, es, e, hc, hx, hy => by
    unfold muxL
    refine (SemBWP.of_semWP (wp_muxW hc (hx x List.mem_cons_self) (hy y List.mem_cons_self))).step ?_
    intro z n₁ _ l₁ ⟨_, hz, _, hzv⟩
    refine (muxL_bwp (xs := xs) (ys := ys) (by simpa using e) (Nat.lt_of_lt_of_le hc l₁)
      (fun w m => Nat.lt_of_lt_of_le (hx w (List.mem_cons_of_mem _ m)) l₁)
      (fun w m => Nat.lt_of_lt_of_le (hy w (List.mem_cons_of_mem _ m)) l₁)).step ?_
    intro l n₂ _ _ ⟨l₂, hl, hlv⟩
    refine .pure fun _ _ _ => ⟨by omega, ?_, ?_⟩
    · intro w m
      rcases List.mem_cons.1 m with rfl | m
      · omega
      · exact hl w m
    · show (V z.id).toNat :: nums V l = _
      rw [hlv, hzv]
      split <;> rfl

theorem nums_shift {zero : W .u64} (z : V zero.id = 0#64) (k : Nat) (xs : List (W .u64)) :
    nums V ((List.replicate k zero ++ xs).take xs.length) = shiftIn k (nums V xs) := by
  simp only [nums, shiftIn, List.map_take, List.map_append, List.map_replicate, List.length_map, z]
  rfl

theorem stageM_bwp {d zero : W .u64} {xs : List (W .u64)} {j n : Nat} {es : ESt} (hj : j < 8) (hd : d.id < n) (hz : zero.id < n)
    (z : V zero.id = 0#64) (hx : ∀ x ∈ xs, x.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (stageM d zero xs j) (fun o n' _ => n ≤ n' ∧ (∀ x ∈ o, x.id < n') ∧
      nums V o = shiftIn ((V d.id).toNat / 2 ^ j % 2 * 2 ^ j) (nums V xs)) := by
  unfold stageM
  bstep e h1
  bstep c h2
  refine (muxL_bwp (by simp) (by wlt) ?_ fun x m => ?_).weaken ?_
  · intro x m
    rcases List.mem_append.1 (List.mem_of_mem_take m) with m | m
    · rw [(List.mem_replicate.1 m).2]; omega
    · have := hx x m; omega
  · have := hx x m; omega
  intro o _ _ _ ⟨_, ho, hv⟩
  refine ⟨by omega, ho, ?_⟩
  have u : (UInt8.ofNat j).toNat = j := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have b : (V c.id).getLsbD 0 = decide ((V d.id).toNat / 2 ^ j % 2 = 1) := by
    rw [h2, maskOf_getLsbD_zero, h1, u, BitVec.getLsbD, Nat.testBit_zero, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hv, b, nums_shift z]
  by_cases t : (V d.id).toNat / 2 ^ j % 2 = 1
  · simp [t]
  · simp [show (V d.id).toNat / 2 ^ j % 2 = 0 by omega, shiftIn_zero]

/-- **`d` zeros in**, however large `d`. -/
theorem shiftM_bwp {d zero : W .u64} {xs : List (W .u64)} {n : Nat} {es : ESt} (len : xs.length ≤ 16) (hd : d.id < n) (hz : zero.id < n)
    (z : V zero.id = 0#64) (hx : ∀ x ∈ xs, x.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (shiftM d zero xs) (fun o n' _ => n ≤ n' ∧ (∀ x ∈ o, x.id < n') ∧
      nums V o = shiftIn (V d.id).toNat (nums V xs)) := by
  unfold shiftM
  refine (stageM_bwp (by decide) hd hz z hx).step ?_
  intro x₀ n₀ _ _ ⟨l₀, h₀, v₀⟩
  refine (stageM_bwp (by decide) (by omega) (by omega) z h₀).step ?_
  intro x₁ n₁ _ _ ⟨l₁, h₁, v₁⟩
  refine (stageM_bwp (by decide) (by omega) (by omega) z h₁).step ?_
  intro x₂ n₂ _ _ ⟨l₂, h₂, v₂⟩
  refine (stageM_bwp (by decide) (by omega) (by omega) z h₂).step ?_
  intro x₃ n₃ _ _ ⟨l₃, h₃, v₃⟩
  bstep k hk
  refine (SemBWP.of_semWP (wp_ltW (by wlt) (by wlt))).step ?_
  intro far n₅ _ _ ⟨_, _, _, hf⟩
  have total : nums V x₃ = shiftIn ((V d.id).toNat % 16) (nums V xs) := by
    rw [v₃, v₂, v₁, v₀, shiftIn_add, shiftIn_add, shiftIn_add]
    congr 1
    simp only [Nat.reducePow]
    omega
  have same : x₃.length = xs.length := by
    have := congrArg List.length total
    simpa [nums, shiftIn_length] using this
  refine (muxL_bwp (by simp [same]) (by wlt) ?_ fun x m => ?_).weaken ?_
  · intro x m; rw [(List.mem_replicate.1 m).2]; omega
  · have := h₃ x m; omega
  intro o _ _ _ ⟨_, ho, hv⟩
  refine ⟨by omega, ho, ?_⟩
  rw [hv, hf, maskOf_getLsbD_zero, hk, total]
  by_cases t : 15 < (V d.id).toNat
  · rw [ite_eq_left (by simpa using t), shiftIn_all (by simp [nums]; omega)]
    simp only [nums, List.map_replicate, List.length_map, z]
    rfl
  · rw [ite_eq_right (by simpa using t), Nat.mod_eq_of_lt (by omega)]

theorem sumM_bwp : ∀ {l : List (W .u64)} {s : W .u64} {n : Nat} {es : ESt}, s.id < n → (∀ x ∈ l, x.id < n) →
    (∀ x ∈ nums V l, x < 65536) → (V s.id).toNat + 65536 * l.length < 2 ^ 64 →
    SemBWP mem sponge CallOk V g gVal n es (sumM s l) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ (V o.id).toNat = (V s.id).toNat + (nums V l).sum)
  | [], s, n, es, hs, _, _, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, hs, by simp [nums]⟩
  | x :: l, s, n, es, hs, hl, hb, room => by
    unfold sumM
    refine (SemBWP.of_semWP (wp_addW hs (hl x List.mem_cons_self))).step ?_
    intro t n₁ _ l₁ ⟨_, ht, _, hv⟩
    have hx : (V x.id).toNat < 65536 := hb _ List.mem_cons_self
    simp only [List.length_cons] at room
    have e : (V t.id).toNat = (V s.id).toNat + (V x.id).toNat := by rw [hv]; exact add_word (by omega)
    refine (sumM_bwp ht (fun w m => Nat.lt_of_lt_of_le (hl w (List.mem_cons_of_mem _ m)) l₁)
      (fun w m => hb w (List.mem_cons_of_mem _ m)) (by omega)).weaken ?_
    intro o n₂ _ _ ⟨l₂, ho, h⟩
    refine ⟨by omega, ho, ?_⟩
    rw [h, e]
    simp only [nums, List.map_cons, List.sum_cons]
    omega

theorem pack4M_bwp {x y z t : W .u64} {n : Nat} {es : ESt} (hx : x.id < n) (hy : y.id < n) (hz : z.id < n) (ht : t.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (pack4M x y z t) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      V o.id = pack4 (V x.id) (V y.id) (V z.id) (V t.id)) := by
  unfold pack4M
  bstep y' h1
  bstep z' h2
  bstep t' h3
  bstep a h4
  bstep b h5
  refine (SemBWP.of_semWP (wp_addW (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, ho, _, h⟩
  refine ⟨by omega, ho, ?_⟩
  rw [h, h4, h5, h1, h2, h3]
  rfl

end

#assert_std_axioms shiftIn_add lanes_pack4 lanesM_bwp shiftM_bwp sumM_bwp pack4M_bwp

end PanZk.Zkvm.Samasika.Book
