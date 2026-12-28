-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.KernelBountyHashRegions
import PanZk.Bushel.GuardedWallet

/-!
# Reading the tape of a kernel bounty book

Rules for `load`, `readWords`, `wordAt` and `expectAlignedAscii`: which bytes of the memory the words
they return are. `seg` cuts the bytes of a frame, and `frame_of_segs` puts the frame that
`digest50` hashes (`Bushel.GuardedWallet.frame`) together from what an entry checked of it.
-/

namespace PanZk.Zkvm.KernelBountyLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.MosaicLeg (Wire packOutsGo)
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs wd wd_shift wordByte wordByte_testBit cellsW fromW shiftL vs_length
  bwp_cellsW bwp_fromW bwp_shiftL Below.mono' uint8_eq_of_testBit)

open PanZk.Zkvm.ProofFission.Book (valN)

set_option autoImplicit false

/-! ## Words of the tape -/

/-- Word `k` of the tape. -/
def tape (mem : Heap) (k : Nat) : Word := wd mem 0#64 k

theorem w64_shr (p : Nat) (h : p < 2 ^ 64) : w64 p >>> 1 = 0#64 + w64 (p / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zero_add, BitVec.toNat_ushiftRight, w64, w64, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega)]

theorem wordFrom_tape (mem : Heap) {p : Nat} (h : p < 2 ^ 64) (i : Nat) : wordFrom mem (w64 p) i = tape mem (p + i) := by
  unfold wordFrom tape
  rw [w64_shr p h, wd_shift]
  congr 1
  have : (w64 p).getLsbD 0 = decide (p % 2 = 1) := by
    rw [w64, BitVec.getLsbD_ofNat, Nat.testBit_zero]; simp
  rw [this]
  by_cases e : p % 2 = 1
  · rw [ite_eq_left (by simpa using e)]; omega
  · rw [ite_eq_right (by simpa using e)]; omega

theorem msgWords_tape (mem : Heap) {p n : Nat} (h : p + n < 2 ^ 64) {i : Nat} (hi : i < n) : msgWords mem (w64 p) i = tape mem (p + i) := by
  unfold msgWords
  rw [← MlDsaBook.w64_add, wordFrom_tape mem (by omega)]
  congr 1
  omega

/-- The bytes of the tape from word `p` on. -/
def framed (mem : Heap) (p : Nat) : Nat → UInt8 := byteOf fun i => tape mem (p + i)

/-- `n` bytes of the frame at word `p`, from byte `a` on. -/
def seg (mem : Heap) (p a n : Nat) : List UInt8 := (List.range n).map fun i => framed mem p (a + i)

theorem seg_length (mem : Heap) (p a n : Nat) : (seg mem p a n).length = n := by simp [seg]

theorem seg_add (mem : Heap) (p a m n : Nat) : seg mem p a (m + n) = seg mem p a m ++ seg mem p (a + m) n := by
  unfold seg
  rw [List.range_add, List.map_append, List.map_map]
  simp only [Function.comp_def, Nat.add_assoc]

theorem msgBytes_tape (mem : Heap) {p n : Nat} (h : p + n < 2 ^ 64) : msgBytes mem (w64 p) n = seg mem p 0 n := by
  unfold msgBytes seg
  rw [bytesOf_congr (g := fun i => tape mem (p + i)) fun i hi => msgWords_tape mem (n := n) (by omega) (by omega)]
  unfold bytesOf framed
  simp only [Nat.zero_add]

/-- Byte `t` of the word that is read at byte `8 p + a`. -/
theorem framed_at (mem : Heap) {p a : Nat} (h : p + a < 2 ^ 60) (t : Nat) :
    byteOf (wordFrom mem (w64 (8 * p + a) >>> 3)) ((w64 (8 * p + a)).toNat % 8 + t) = framed mem p (a + t) := by
  have e : (w64 (8 * p + a)).toNat = 8 * p + a := by rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have s : w64 (8 * p + a) >>> 3 = w64 (p + a / 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, e, w64, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [e, s]
  unfold framed byteOf
  rw [wordFrom_tape mem (by omega), show p + a / 8 + ((8 * p + a) % 8 + t) / 8 = p + (a + t) / 8 by omega,
    show ((8 * p + a) % 8 + t) % 8 = (a + t) % 8 by omega]

/-! ## Rules -/

theorem valN_testBit : ∀ (l : List Word) (i : Nat), (valN l).testBit i = (l.getD (i / 64) 0#64).getLsbD (i % 64)
  | [], i => by simp [valN]
  | x :: l, i => by
    have hx := x.isLt
    unfold valN
    rw [show x.toNat + 18446744073709551616 * valN l = 2 ^ 64 * valN l + x.toNat by omega, Nat.testBit_two_pow_mul_add _ hx]
    by_cases h : i < 64
    · rw [ite_eq_left h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, BitVec.testBit_toNat]; rfl
    · rw [ite_eq_right h, valN_testBit l, show i / 64 = (i - 64) / 64 + 1 by omega, show (i - 64) % 64 = i % 64 by omega]
      rfl

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem load_bwp {i : Wire} (hi : i.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (load i) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ (gVal = true → V o.id = wordFrom mem (V i.id) 0)) := by
  unfold load
  refine (SemBWP.of_semWP (wp_shrW hi)).step ?_
  intro c n₁ _ l₁ ⟨_, bc, _, hc⟩
  refine (bwp_consReadW (p := c.toConsPtr) bc).step ?_
  intro x n₂ _ l₂ ⟨_, b1, b2, hm, _⟩
  dsimp only
  refine (SemBWP.of_semWP (wp_bit0W (by omega))).step ?_
  intro b n₃ _ l₃ ⟨_, bb, _, hb⟩
  refine (SemBWP.of_semWP (wp_muxW bb (by omega) (by omega))).weaken ?_
  intro o n₄ _ _ ⟨_, bo, _, ho⟩
  refine ⟨by omega, bo, fun t => ?_⟩
  obtain ⟨m1, m2⟩ := hm t
  rw [ho, hb, maskOf_getLsbD_zero, m1, m2]
  show (if (V i.id).getLsbD 0 = true then (mem (V c.id)).2 else (mem (V c.id)).1) = _
  rw [hc]
  unfold wordFrom wd
  cases (V i.id).getLsbD 0 <;> simp [w64] <;> rfl

theorem load_lit (k : Nat) (hk : k < 2 ^ 64) :
    SemBWP mem sponge CallOk V g gVal n es (do load (← lit k)) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ (gVal = true → V o.id = tape mem k)) := by
  unfold lit
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro c n₁ _ l₁ ⟨_, bc, _, hc⟩
  refine (load_bwp bc).weaken ?_
  intro o _ _ _ ⟨_, bo, ho⟩
  refine ⟨by omega, bo, fun t => ?_⟩
  rw [ho t, hc, wordFrom_tape mem hk, Nat.add_zero]

theorem plus_bwp {x : Wire} (k : Nat) (hx : x.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (plus x k) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = V x.id + w64 k) := by
  unfold plus
  refine (SemBWP.of_semWP (wp_addKW hx)).weaken ?_
  intro o _ _ _ ⟨_, bo, _, ho⟩
  exact ⟨by omega, bo, ho⟩

theorem lit_bwp (k : Nat) :
    SemBWP mem sponge CallOk V g gVal n es (lit k) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = w64 k) := by
  unfold lit
  refine (SemBWP.of_semWP (wp_constW _)).weaken ?_
  intro o _ _ _ ⟨_, bo, _, ho⟩
  exact ⟨by omega, bo, ho⟩

theorem loadRoot_lit (k : Nat) (hk : k + 3 < 2 ^ 64) :
    SemBWP mem sponge CallOk V g gVal n es (do loadRoot (← lit k)) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (gVal = true → o.v V = ⟨tape mem k, tape mem (k + 1), tape mem (k + 2), tape mem (k + 3)⟩)) := by
  refine (lit_bwp k).step ?_
  intro c n₁ _ l₁ ⟨_, bc, hc⟩
  have at_ : ∀ j, j < 4 → wordFrom mem (V c.id + w64 j) 0 = tape mem (k + j) := by
    intro j hj
    rw [hc, ← MlDsaBook.w64_add, wordFrom_tape mem (by omega), Nat.add_zero]
  unfold loadRoot
  refine (load_bwp bc).step ?_
  intro o₀ n₂ _ l₂ ⟨_, b0, h0⟩
  refine (plus_bwp 1 (by omega)).step ?_
  intro c₁ n₃ _ l₃ ⟨_, bc1, hc1⟩
  refine (load_bwp bc1).step ?_
  intro o₁ n₄ _ l₄ ⟨_, b1, h1⟩
  refine (plus_bwp 2 (by omega)).step ?_
  intro c₂ n₅ _ l₅ ⟨_, bc2, hc2⟩
  refine (load_bwp bc2).step ?_
  intro o₂ n₆ _ l₆ ⟨_, b2, h2⟩
  refine (plus_bwp 3 (by omega)).step ?_
  intro c₃ n₇ _ l₇ ⟨_, bc3, hc3⟩
  refine (load_bwp bc3).step ?_
  intro o₃ n₈ _ l₈ ⟨_, b3, h3⟩
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, fun t => ?_⟩
  refine Dg.ext ?_ ?_ ?_ ?_
  · show V o₀.id = tape mem k
    have := at_ 0 (by decide)
    rw [w64_zero, Nat.add_zero] at this
    rw [h0 t, this]
  · show V o₁.id = _
    rw [h1 t, hc1, at_ 1 (by decide)]
  · show V o₂.id = _
    rw [h2 t, hc2, at_ 2 (by decide)]
  · show V o₃.id = _
    rw [h3 t, hc3, at_ 3 (by decide)]

/-- Either list, word by word. -/
theorem muxL_bwp {b : W .mask} {xs ys : List Wire} (len : xs.length = ys.length) (hb : b.id < n) (hx : Below xs n) (hy : Below ys n) :
    SemBWP mem sponge CallOk V g gVal n es ((xs.zip ys).mapM fun (x, y) => muxW b y x) (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = xs.length ∧
      ∀ i, (vs V o).getD i 0#64 = if (V b.id).getLsbD 0 then (vs V ys).getD i 0#64 else (vs V xs).getD i 0#64) := by
  refine (mapM_bwp (P := fun (a : Wire × Wire) v => v = if (V b.id).getLsbD 0 then V a.2.id else V a.1.id) (xs.zip ys) (Nat.le_refl _) ?_).weaken ?_
  · rintro ⟨x, y⟩ hm n₁ _ le
    have := List.of_mem_zip hm
    refine (SemBWP.of_semWP (wp_muxW (by omega) (Nat.lt_of_lt_of_le (hy y this.2) le) (Nat.lt_of_lt_of_le (hx x this.1) le))).weaken ?_
    intro o _ _ _ ⟨_, bo, _, ho⟩
    exact ⟨by omega, bo, ho⟩
  · intro o _ _ _ ⟨l, bo, lo, ho⟩
    have lo : o.length = xs.length := by rw [lo, List.length_zip, len, Nat.min_self]
    refine ⟨l, bo, lo, fun i => ?_⟩
    by_cases h : i < xs.length
    · have := ho i (xs[i], ys[i]'(by omega)) (by rw [List.getElem?_eq_getElem (by rw [List.length_zip]; omega), List.getElem_zip])
      rw [this]
      simp [vs, List.getD_eq_getElem?_getD, h, show i < ys.length by omega]
    · have none : ∀ l : List Wire, l.length = xs.length → (vs V l).getD i 0#64 = 0#64 := fun l hl => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [vs_length]; omega)]; rfl
      rw [none o lo, none xs rfl, none ys len.symm]
      split <;> rfl

theorem list_eq {l m : List Word} (len : l.length = m.length) (h : ∀ i, l.getD i 0#64 = m.getD i 0#64) : l = m :=
  List.ext_getElem len fun i h1 h2 => by
    have := h i
    simpa [List.getD_eq_getElem?_getD, h1, h2] using this

theorem shiftList_bwp {b : W .mask} {k : Nat} (hk : 0 < k ∧ k < 64) {xs : List Wire} (hb : b.id < n) (hx : Below xs n) :
    SemBWP mem sponge CallOk V g gVal n es (shiftList b k xs) (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = xs.length ∧
      valN (vs V o) = valN (vs V xs) / 2 ^ (if (V b.id).getLsbD 0 then k else 0)) := by
  unfold shiftList
  refine (bwp_shiftL hk xs hx).step ?_
  intro ys n₁ _ l₁ ⟨_, hy, ly, vy⟩
  refine (muxL_bwp ly.symm (by omega) (Below.mono' hx l₁) hy).weaken ?_
  intro o _ _ _ ⟨_, bo, lo, ho⟩
  refine ⟨by omega, bo, lo, ?_⟩
  by_cases h : (V b.id).getLsbD 0
  · rw [ite_eq_left h, ← vy]
    exact congrArg valN (list_eq (by rw [vs_length, vs_length, lo, ly]) fun i => by rw [ho i, ite_eq_left h])
  · rw [ite_eq_right h, Nat.pow_zero, Nat.div_one]
    exact congrArg valN (list_eq (by rw [vs_length, vs_length, lo]) fun i => by rw [ho i, ite_eq_right h])

/-- `m` words from the byte address `a`: byte by byte. -/
theorem readWords_bwp {a : Wire} (m : Nat) (ha : a.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (readWords a m) (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = m ∧
      (gVal = true → ∀ j, j < m → ∀ t, t < 8 → wordByte ((vs V o).getD j 0#64) t =
        byteOf (wordFrom mem (V a.id >>> 3)) ((V a.id).toNat % 8 + (8 * j + t)))) := by
  unfold readWords
  mstep i hi
  mstep c hc
  refine (bwp_cellsW (by widx) ((m + 3) / 2) 0 (Nat.le_refl _)).step ?_
  intro cells _ _ _ ⟨_, bcs, lcs, hcs⟩
  mstep h0 e0
  refine (bwp_fromW (by widx) cells (m + 1) (Nat.le_refl _) (Below.mono' bcs (by omega)) (by omega)).step ?_
  intro x₀ _ _ _ ⟨_, b₀, l₀, v₀⟩
  mstep h1 e1
  refine (shiftList_bwp (k := 8) (by decide) (by widx) (Below.mono' b₀ (by omega))).step ?_
  intro x₁ _ _ _ ⟨_, b₁, l₁, v₁⟩
  mstep a2 ha2
  mstep h2 e2
  refine (shiftList_bwp (k := 16) (by decide) (by widx) (Below.mono' b₁ (by omega))).step ?_
  intro x₂ _ _ _ ⟨_, b₂, l₂, v₂⟩
  mstep a3 ha3
  mstep h3 e3
  refine (bwp_shiftL (k := 32) (by decide) x₂ (Below.mono' b₂ (by omega))).step ?_
  intro y _ _ _ ⟨_, by_, ly, vy⟩
  refine (muxL_bwp (by rw [List.length_take, List.length_take, ly]) (by widx) (fun w hw => Nat.lt_of_lt_of_le (b₂ w (List.mem_of_mem_take hw)) (by omega))
    fun w hw => by_ w (List.mem_of_mem_take hw)).weaken ?_
  intro o _ _ _ ⟨_, bo, lo, ho⟩
  refine ⟨by omega, bo, by rw [lo, List.length_take, l₂, l₁, l₀]; omega, fun t => ?_⟩
  intro j hj b hb
  have take : ∀ l : List Wire, (vs V (l.take m)).getD j 0#64 = (vs V l).getD j 0#64 := fun l => by
    simp [vs, List.map_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
  have bit : ∀ (x : Word) (k : Nat), x.getLsbD k = decide (x.toNat / 2 ^ k % 2 = 1) := fun x k => by
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  have whole : ∀ k, k < 64 → ((vs V o).getD j 0#64).getLsbD k = (valN (vs V x₀)).testBit (8 * ((V a.id).toNat % 8) + 64 * j + k) := by
    intro k hk
    have low : ∀ l : List Word, (l.getD j 0#64).getLsbD k = (valN l).testBit (64 * j + k) := fun l => by
      rw [valN_testBit, show (64 * j + k) / 64 = j by omega, show (64 * j + k) % 64 = k by omega]
    rw [ho j, take, take, e3, maskOf_getLsbD_zero, ha3, bit _ 0, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [apply_ite (fun x : Word => x.getLsbD k), low, low, vy, v₂, v₁, e2, e1, maskOf_getLsbD_zero, maskOf_getLsbD_zero, ha2, bit _ 0, bit _ 0, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    simp only [Nat.testBit_div_two_pow, decide_eq_true_eq, Nat.pow_zero, Nat.div_one, show (1 : UInt8).toNat = 1 from rfl, show (2 : UInt8).toNat = 2 from rfl]
    split <;> split <;> split <;> congr 1 <;> omega
  apply uint8_eq_of_testBit
  intro k hk
  rw [wordByte_testBit, decide_eq_true hk, Bool.true_and, whole _ (by omega), valN_testBit, byteOf, wordByte_testBit, decide_eq_true hk, Bool.true_and]
  have s8 : (V a.id).toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [v₀ _ (by omega), hcs _ (by split <;> omega), ite_eq_left t, hc, hi, e0, maskOf_getLsbD_zero, hi]
  unfold wordFrom
  rw [Nat.mul_zero, Nat.zero_add]
  simp only [show (3 : UInt8).toNat = 3 from rfl]
  congr 2 <;> omega

theorem wordAt_bwp {a : Wire} (off : Nat) (ha : a.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (wordAt a off) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      (gVal = true → ∀ t, t < 8 → wordByte (V o.id) t = byteOf (wordFrom mem ((V a.id + w64 off) >>> 3)) ((V a.id + w64 off).toNat % 8 + t))) := by
  unfold wordAt
  have go : ∀ {x : Wire} {n₁ : Nat} {es₁ : ESt}, n ≤ n₁ → x.id < n₁ → V x.id = V a.id + w64 off →
      SemBWP mem sponge CallOk V g gVal n₁ es₁ (do let ws ← readWords x 1; pure (ws[0]?.getD (← lit 0))) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
        (gVal = true → ∀ t, t < 8 → wordByte (V o.id) t = byteOf (wordFrom mem ((V a.id + w64 off) >>> 3)) ((V a.id + w64 off).toNat % 8 + t))) := by
    intro x n₁ es₁ le bx hx
    refine (readWords_bwp 1 bx).step ?_
    intro ws n₂ _ l₂ ⟨_, bw, lw, hw⟩
    refine (lit_bwp 0).step ?_
    intro z n₃ _ l₃ ⟨_, _, _⟩
    match ws, lw with
    | [w], _ =>
      refine .pure fun _ _ _ => ⟨by omega, Nat.lt_of_lt_of_le (bw w (by simp)) l₃, fun t b hb => ?_⟩
      have := hw t 0 (by decide) b hb
      rw [hx, Nat.mul_zero, Nat.zero_add] at this
      exact this
  by_cases h : off = 0
  · subst h
    simp only [beq_self_eq_true, ↓reduceIte]
    refine (SemBWP.pure (a := a) (Post := fun y n' _ => a = y ∧ n = n') (fun _ _ _ => ⟨rfl, rfl⟩)).step ?_
    rintro _ _ _ _ ⟨rfl, rfl⟩
    exact go (Nat.le_refl _) ha (w64_zero _).symm
  · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]
    refine (plus_bwp off ha).step ?_
    intro x n₁ _ l₁ ⟨_, bx, hx⟩
    exact go l₁ bx hx

/-- The chunks of an aligned literal are the words of the tape there. -/
theorem expectAligned_bwp (s : String) {W : Wire} {p : Nat} (hp : p + s.toUTF8.toList.length < 2 ^ 60) (hW : W.id < n) (vW : V W.id = w64 p) :
    SemBWP mem sponge CallOk V g gVal n es (expectAlignedAscii W s) (fun _ n' _ => n ≤ n' ∧ (gVal = true →
      ∀ c ∈ (packChunksLE s.toUTF8.toList).zipIdx, tape mem (p + c.2) &&& w64 c.1.2 = w64 c.1.1)) := by
  unfold expectAlignedAscii
  dsimp only
  have small : ∀ c ∈ (packChunksLE s.toUTF8.toList).zipIdx, c.2 < 2 ^ 60 - p := by
    rintro ⟨x, i⟩ hc
    have := (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hc)).1
    have e : (packChunksLE s.toUTF8.toList).length = (s.toUTF8.toList.length + 7) / 8 := by simp [packChunksLE]
    dsimp only at this ⊢
    omega
  refine (forIn_bwp (fun l (_ : PUnit) m => n ≤ m ∧ (∀ c ∈ l, c ∈ (packChunksLE s.toUTF8.toList).zipIdx) ∧ (gVal = true →
    ∀ c ∈ (packChunksLE s.toUTF8.toList).zipIdx, c ∈ l ∨ tape mem (p + c.2) &&& w64 c.1.2 = w64 c.1.1)) ?_ _ _ ⟨Nat.le_refl _, fun _ h => h, fun _ c h => .inl h⟩).step ?_
  · rintro ⟨⟨val, mask⟩, ci⟩ l _ m es ⟨le, sub, h⟩
    dsimp only
    have bound := small _ (sub _ List.mem_cons_self)
    dsimp only at bound
    refine (plus_bwp ci (by omega)).step ?_
    intro a n₁ _ l₁ ⟨_, ba, ha⟩
    refine (load_bwp ba).step ?_
    intro w n₂ _ l₂ ⟨_, bw, hw⟩
    have ew : gVal = true → V w.id = tape mem (p + ci) := fun t => by
      rw [hw t, ha, vW, ← MlDsaBook.w64_add, wordFrom_tape mem (by omega), Nat.add_zero]
    have close : ∀ n₃, n₂ ≤ n₃ → (gVal = true → V w.id &&& w64 mask = w64 val) → n ≤ n₃ ∧ (∀ c ∈ l, c ∈ (packChunksLE s.toUTF8.toList).zipIdx) ∧ (gVal = true →
        ∀ c ∈ (packChunksLE s.toUTF8.toList).zipIdx, c ∈ l ∨ tape mem (p + c.2) &&& w64 c.1.2 = w64 c.1.1) := by
      intro n₃ l₃ eq
      refine ⟨by omega, fun c hc => sub c (List.mem_cons_of_mem _ hc), fun t c hc => ?_⟩
      rcases h t c hc with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr (by rw [← ew t]; exact eq t)
        · exact .inl h
      · exact .inr h
    by_cases full : mask = 2 ^ 64 - 1
    · subst full
      simp only [beq_self_eq_true, ↓reduceIte]
      refine (lit_bwp val).step ?_
      intro v n₃ _ l₃ ⟨_, bv, hv⟩
      refine (SemBWP.of_semWP (wp_requireEqW (by omega) bv)).step ?_
      intro _ n₄ _ l₄ ⟨_, _, eq⟩
      refine .pure fun _ _ _ => ⟨_, rfl, close _ (by omega) fun t => ?_⟩
      rw [eq t, hv, show w64 (2 ^ 64 - 1) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
    · simp only [beq_false_of_ne full, Bool.false_eq_true, ↓reduceIte]
      refine (lit_bwp mask).step ?_
      intro k n₃ _ l₃ ⟨_, bk, hk⟩
      refine (SemBWP.of_semWP (wp_andW (by omega) bk)).step ?_
      intro u n₄ _ l₄ ⟨_, bu, _, hu⟩
      refine (lit_bwp val).step ?_
      intro v n₅ _ l₅ ⟨_, bv, hv⟩
      refine (SemBWP.of_semWP (wp_requireEqW (by omega) bv)).step ?_
      intro _ n₆ _ l₆ ⟨_, _, eq⟩
      refine .pure fun _ _ _ => ⟨_, rfl, close _ (by omega) fun t => ?_⟩
      have := eq t
      rwa [hu, hk, hv] at this
  · intro _ n₁ _ _ ⟨le, _, h⟩
    exact .pure fun _ _ _ => ⟨le, fun t c hc => (h t c hc).resolve_left (by simp)⟩

end

/-! ## The frame that is hashed -/

open PanZk.Bushel.GuardedWallet (frame)
open PanZk.Bushel.PqSmartWallet (le)

/-- Eight bytes that are a word's. -/
theorem seg_word {mem : Heap} {p a : Nat} {v : Word} (h : ∀ t, t < 8 → wordByte v t = framed mem p (a + t)) : seg mem p a 8 = (List.range 8).map (wordByte v) :=
  List.map_congr_left fun t ht => (h t (List.mem_range.1 ht)).symm

theorem seg_aligned (mem : Heap) (p k : Nat) : seg mem p (8 * k) 8 = (List.range 8).map (wordByte (tape mem (p + k))) :=
  seg_word fun t ht => by unfold framed byteOf; rw [show (8 * k + t) / 8 = k by omega, show (8 * k + t) % 8 = t by omega]

/-- The bytes of a masked word below the mask. -/
theorem wordByte_and (x m : Word) (t : Nat) (h : wordByte m t = 0xff) : wordByte (x &&& m) t = wordByte x t := by
  apply uint8_eq_of_testBit
  intro k hk
  have := congrArg (fun b : UInt8 => b.toNat.testBit k) h
  simp only [wordByte_testBit, decide_eq_true hk, Bool.true_and] at this ⊢
  have ff : ∀ k, k < 8 → (0xff : UInt8).toNat.testBit k = true := by decide
  rw [BitVec.getLsbD_and, this, ff k hk, Bool.and_true]

#assert_std_axioms load_bwp loadRoot_lit readWords_bwp wordAt_bwp expectAligned_bwp msgBytes_tape

end PanZk.Zkvm.KernelBountyLeg
