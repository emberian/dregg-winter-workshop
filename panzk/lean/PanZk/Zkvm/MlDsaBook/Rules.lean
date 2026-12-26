-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsaBook.Program
import PanZk.Zkvm.ProofFission.Limbs
import PanZk.Keccak.Keccak256Slab

/-!
# Rules for the pieces of the signature book's regions

`wd mem p i` is the word `i` of the array at the cell `p`. Each piece of `Program` has one rule, which says of its result's values what the piece computes; a region's proof uses the rules and does not open the pieces.
-/

namespace PanZk.Zkvm.MlDsaBook

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ProofFission.Book (valN Below)
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW w64 recAt)
open Dsig.Compiler.SlabKeccak (keccakRoundBV keccakP12 keccakF roundRows rcF chiRow_sat_iff)

set_option autoImplicit false

/-- The values of the wires. -/
def vs (V : Nat → Word) (l : List (W .u64)) : List Word := l.map fun w => V w.id

/-- Word `i` of the array at the cell `p`, two words a cell. -/
def wd (mem : Heap) (p : Word) (i : Nat) : Word := if i % 2 = 0 then (mem (p + w64 (i / 2))).1 else (mem (p + w64 (i / 2))).2

/-- The hash port gives, for 25 words, their permutation by the last twelve rounds of Keccak-f. -/
def IsPerm (sponge : SpongeRel) : Prop :=
  ∀ ins outs : List Word, ins.length = 25 → outs.length = 25 → sponge (ins ++ outs) → ∀ i, i < 25 → outs.getD i 0#64 = keccakP12 (fun j => ins.getD j 0#64) i

theorem w64_add (a b : Nat) : w64 (a + b) = w64 a + w64 b := by simp [w64, BitVec.ofNat_add]

theorem wd_shift (mem : Heap) (p : Word) (k i : Nat) : wd mem (p + w64 k) i = wd mem p (2 * k + i) := by
  unfold wd
  rw [show (2 * k + i) % 2 = i % 2 by omega, show (2 * k + i) / 2 = k + i / 2 by omega, w64_add, BitVec.add_assoc]

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem vs_length (l : List (W .u64)) : (vs V l).length = l.length := by simp [vs]

theorem agree_at {es es' : ESt} {i : Nat} (hext : es.Extends es') (hAg : Agree V es') (hi : i < es.vals.length) : es.v i = V i :=
  ((Agree.of_extends hext hAg) i hi).symm

theorem pushed (es : ESt) (xs : List Word) {k : Nat} : (es.pushAll xs).v (es.vals.length + k) = xs.getD k 0#64 := by
  simp only [ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), show es.vals.length + k - es.vals.length = k by omega]

theorem getD_range (m : Nat) (f : Nat → Word) {k : Nat} (h : k < m) : ((List.range m).map f).getD k 0#64 = f k := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_vs (l : List (W .u64)) (d : W .u64) {i : Nat} (h : i < l.length) : (vs V l).getD i 0#64 = V (l.getD i d).id := by
  simp [vs, List.getD_eq_getElem?_getD, h]

theorem bwp_permW (hp : IsPerm sponge) {st : List (W .u64)} (hs : Below st n) (len : st.length = 25) :
    SemBWP mem sponge CallOk V g gVal n es (permW st) (fun o n' _ => n < n' ∧ Below o n' ∧ o.length = 25 ∧
      ∀ i, i < 25 → (vs V o).getD i 0#64 = keccakP12 (fun j => (vs V st).getD j 0#64) i) := ⟨by
  intro hlen _ _ hAg _ hLog
  let es' := estep es (.hashAl (st.map W.id) 25)
  change Agree V es' at hAg
  change ∀ qr ∈ es'.log, _ at hLog
  have hext : es.Extends es' := (estep_vals_len_and_extends es (.hashAl (st.map W.id) 25) rfl).2
  have hlen' : es'.vals.length = n + 25 := by rw [(estep_vals_len_and_extends es (.hashAl (st.map W.id) 25) rfl).1, hlen]; rfl
  have hins : (st.map W.id).map es.v = vs V st := by
    rw [List.map_map]
    exact List.map_congr_left fun w hw => agree_at hext hAg (by rw [hlen]; exact hs w hw)
  have hq : (Query.hash ((st.map W.id).map es.v) 25, es.reply) ∈ es'.log := List.mem_append_right _ List.mem_cons_self
  obtain ⟨rl, hsp⟩ := (hLog _ hq).1
  rw [hins] at hsp
  have hget : ∀ k, k < 25 → V (n + k) = es.reply.getD k 0#64 := fun k hk => by
    rw [hAg (n + k) (by omega), ← hlen]
    exact (pushed (es.ask _) _).trans (getD_range 25 _ hk)
  refine ⟨by show n < n + 25; omega, ?_, (List.length_map _).trans List.length_range, fun i hi => ?_⟩
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
    have := List.mem_range.1 hi
    show n + i < n + 25; omega
  · have := hp (vs V st) es.reply (by rw [vs_length, len]) rl hsp i hi
    rw [← this, ← hget i hi]
    show ((((List.range 25).map fun i => (⟨n + i⟩ : W .u64))).map fun w => V w.id).getD i 0#64 = _
    rw [List.map_map]; exact getD_range 25 _ hi⟩

theorem bwp_blockW {c : HostedCircuit} {ins : List (W .u64)} (hs : Below ins n) :
    SemBWP mem sponge CallOk V g gVal n es (blockW c ins) (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = c.val.outputWords ∧
      ∃ v, c.val.Sat v ∧ (∀ i, i < c.val.inputWords → v i = (vs V ins).getD i 0#64) ∧ ∀ j, j < c.val.outputWords → (vs V o).getD j 0#64 = v (c.val.outputOffset + j)) := ⟨by
  intro hlen _ _ hAg _ hLog
  let es' := estep es (.block c (ins.map W.id))
  change Agree V es' at hAg
  change ∀ qr ∈ es'.log, _ at hLog
  have hext : es.Extends es' := (estep_vals_len_and_extends es (.block c (ins.map W.id)) rfl).2
  have hlen' : es'.vals.length = n + c.val.outputWords := by rw [(estep_vals_len_and_extends es (.block c (ins.map W.id)) rfl).1, hlen]; rfl
  have hins : (ins.map W.id).map es.v = vs V ins := by
    rw [List.map_map]
    exact List.map_congr_left fun w hw => agree_at hext hAg (by rw [hlen]; exact hs w hw)
  have hq : (Query.block c.val ((List.range c.val.inputWords).map fun i => ((ins.map W.id).map es.v).getD i 0#64), es.reply) ∈ es'.log :=
    List.mem_append_right _ List.mem_cons_self
  obtain ⟨v, sat, hi, hr⟩ := (hLog _ hq).1
  have hget : ∀ k, k < c.val.outputWords → V (n + k) = es.reply.getD k 0#64 := fun k hk => by
    rw [hAg (n + k) (by omega), ← hlen]
    exact (pushed (es.ask _) _).trans (getD_range _ _ hk)
  refine ⟨by show n ≤ n + c.val.outputWords; omega, ?_, (List.length_map _).trans List.length_range, v, sat, fun i h => ?_, fun j hj => ?_⟩
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
    have := List.mem_range.1 hi
    show n + i < n + c.val.outputWords; omega
  · rw [hi i h, getD_range _ _ h, hins]
  · show ((((List.range c.val.outputWords).map fun i => (⟨n + i⟩ : W .u64))).map fun w => V w.id).getD j 0#64 = _
    rw [List.map_map]
    refine (getD_range _ _ hj).trans ((hget j hj).trans ?_)
    rw [hr]; exact getD_range _ _ hj⟩

/-! ## Keccak-f -/

theorem firstHalf_rounds {w : Nat → Word} (h : firstHalfCircuit.Sat w) : ∀ k, k ≤ 12 → ∀ i, i < 25 →
    w (25 * k + i) = Dsig.Compiler.SlabKeccak.keccakFRounds k w i := by
  have row : ∀ k, k < 12 → ∀ i, i < 25 → w (25 * k + 25 + i) = keccakRoundBV (rcF k) (fun j => w (25 * k + j)) i := fun k hk i hi => by
    have m : slabRowToWord (Dsig.Compiler.SlabKeccak.chiRow (25 * k) (rcF k) i) ∈ firstHalfCircuit.andRows :=
      List.mem_map_of_mem (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, List.mem_map_of_mem (List.mem_range.2 hi)⟩)
    exact (chiRow_sat_iff w _ _ i).1 ((slabRowToWord_sat_iff _ w).1 (h.1 _ m))
  intro k
  induction k with
  | zero => intro _ i _; simp [Dsig.Compiler.SlabKeccak.keccakFRounds]
  | succ k ih =>
    intro hk i hi
    rw [show 25 * (k + 1) + i = 25 * k + 25 + i by omega, row k (by omega) i hi, Dsig.Compiler.SlabKeccak.keccakFRounds_succ]
    exact Dsig.Compiler.SlabKeccak.keccakRoundBV_congr _ (fun j hj => ih (by omega) j hj) i

/-- Twelve rounds, and the port's twelve, are Keccak-f. -/
theorem halves_are_keccak (s : Nat → Word) (i : Nat) : keccakP12 (Dsig.Compiler.SlabKeccak.keccakFRounds 12 s) i = keccakF s i := by
  have : ∀ k, k ≤ 12 → Dsig.Compiler.SlabKeccak.keccakRounds k (Dsig.Compiler.SlabKeccak.keccakFRounds 12 s) = Dsig.Compiler.SlabKeccak.keccakFRounds (12 + k) s := by
    intro k
    induction k with
    | zero => intro _; simp only [Dsig.Compiler.SlabKeccak.keccakRounds, List.range_zero, List.foldl_nil, Nat.add_zero]
    | succ k ih =>
      intro hk
      rw [Dsig.Compiler.SlabKeccak.keccakRounds_succ, ih (by omega), show 12 + (k + 1) = 12 + k + 1 by omega, Dsig.Compiler.SlabKeccak.keccakFRounds_succ]
      simp only [Dsig.Compiler.SlabKeccak.rc12, rcF]
  have h := this 12 (Nat.le_refl _)
  simp only [keccakP12, keccakF, h]

theorem bwp_keccakW (hp : IsPerm sponge) {st : List (W .u64)} (hs : Below st n) :
    SemBWP mem sponge CallOk V g gVal n es (keccakW st) (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = 25 ∧
      ∀ i, i < 25 → (vs V o).getD i 0#64 = keccakF (fun j => (vs V st).getD j 0#64) i) := by
  unfold keccakW
  refine (bwp_blockW hs).step ?_
  intro x n₁ _ _ ⟨le, bx, lx, v, sat, hin, hout⟩
  refine (bwp_permW hp bx lx).weaken ?_
  intro o n₂ _ _ ⟨lt, bo, lo, ho⟩
  refine ⟨by omega, bo, lo, fun i hi => ?_⟩
  rw [ho i hi, ← halves_are_keccak _ i]
  refine Dsig.Compiler.SlabKeccak.keccakRounds_congr (fun j hj => ?_) 12 i hi
  rw [hout j hj]
  refine (firstHalf_rounds sat 12 (Nat.le_refl _) j hj).trans ?_
  exact Dsig.Compiler.SlabKeccak.keccakFRounds_congr (fun k hk => hin k hk) 12 j hj

/-! ## Lists of words -/

theorem below_nil : Below [] n := fun _ h => absurd h List.not_mem_nil

theorem Below.mono' {l : List (W .u64)} {m : Nat} (h : Below l n) (le : n ≤ m) : Below l m := fun w hw => Nat.lt_of_lt_of_le (h w hw) le

theorem bwp_cellsW {p : W .u64} (hp : p.id < n) : ∀ (m k : Nat) {n' : Nat} {es' : ESt}, n ≤ n' →
    SemBWP mem sponge CallOk V g gVal n' es' (cellsW p k m) (fun o n₂ _ => n' ≤ n₂ ∧ Below o n₂ ∧ o.length = 2 * m ∧
      ∀ i, i < 2 * m → (vs V o).getD i 0#64 = if gVal then wd mem (V p.id) (2 * k + i) else 0#64)
  | 0, k, n', es', le => by
    unfold cellsW
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, below_nil, rfl, fun i hi => absurd hi (by omega)⟩
  | m + 1, k, n', es', le => by
    unfold cellsW
    refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
    intro a n₁ _ _ ⟨l₁, a₁, _, ha⟩
    refine (bwp_consReadW (p := a.toConsPtr) a₁).step ?_
    intro c n₂ _ _ ⟨l₂, c₁, c₂, hc, hz⟩
    refine (bwp_cellsW hp m (k + 1) (by omega)).step ?_
    intro r n₃ _ _ ⟨l₃, br, lr, hr⟩
    refine .pure fun _ _ _ => ⟨by omega, ?_, by simp only [List.length_cons, lr]; omega, fun i hi => ?_⟩
    · intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · omega
      rcases List.mem_cons.1 hw with rfl | hw
      · omega
      · exact br w hw
    · have e : V a.toConsPtr.id = V p.id + w64 k := ha
      rw [e] at hc
      match i with
      | 0 =>
        show V c.1.id = _
        cases gVal with
        | true => rw [(hc rfl).1]; simp only [wd, Nat.add_zero, show 2 * k % 2 = 0 by omega, ite_true, show 2 * k / 2 = k by omega]
        | false => exact (hz rfl).1
      | 1 =>
        show V c.2.id = _
        cases gVal with
        | true => rw [(hc rfl).2]; simp only [wd, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]; rfl
        | false => exact (hz rfl).2
      | i + 2 =>
        show (vs V r).getD i 0#64 = _
        rw [hr i (by omega), show 2 * (k + 1) + i = 2 * k + (i + 2) by omega]

theorem bwp_sameL (gT : gVal = true) : ∀ (xs ys : List (W .u64)) {n : Nat} {es : ESt}, Below xs n → Below ys n →
    SemBWP mem sponge CallOk V g gVal n es (sameL xs ys) (fun _ n' _ => n ≤ n' ∧ ∀ i, i < xs.length → i < ys.length → (vs V xs).getD i 0#64 = (vs V ys).getD i 0#64)
  | [], _, _, _, _, _ => by unfold sameL; exact .pure fun _ _ _ => ⟨Nat.le_refl _, fun i h => absurd h (by simp)⟩
  | _ :: _, [], _, _, _, _ => by unfold sameL; exact .pure fun _ _ _ => ⟨Nat.le_refl _, fun i _ h => absurd h (by simp)⟩
  | x :: xs, y :: ys, n, es, hx, hy => by
    unfold sameL
    refine (SemBWP.of_semWP (wp_requireEqW (hx x List.mem_cons_self) (hy y List.mem_cons_self))).step ?_
    intro _ n₁ _ _ ⟨l₁, _, h⟩
    refine (bwp_sameL gT xs ys (fun w m => Nat.lt_of_lt_of_le (hx w (List.mem_cons_of_mem _ m)) (by omega)) (fun w m => Nat.lt_of_lt_of_le (hy w (List.mem_cons_of_mem _ m)) (by omega))).weaken ?_
    intro _ n₂ _ _ ⟨l₂, hr⟩
    refine ⟨by omega, fun i hi hj => ?_⟩
    match i with
    | 0 => exact h gT
    | i + 1 => exact hr i (by simpa using hi) (by simpa using hj)

theorem bwp_fromW {s : W .mask} (hs : s.id < n) : ∀ (l : List (W .u64)) (m : Nat) {n' : Nat} {es' : ESt}, n ≤ n' → Below l n' → m < l.length →
    SemBWP mem sponge CallOk V g gVal n' es' (fromW s l m) (fun o n₂ _ => n' ≤ n₂ ∧ Below o n₂ ∧ o.length = m ∧
      ∀ i, i < m → (vs V o).getD i 0#64 = (vs V l).getD (i + if (V s.id).getLsbD 0 then 1 else 0) 0#64)
  | l, 0, n', es', _, _, _ => by
    have : fromW s l 0 = pure [] := by cases l with | nil => rfl | cons x l => cases l <;> rfl
    rw [this]
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, below_nil, rfl, fun i h => absurd h (by omega)⟩
  | [], m + 1, _, _, _, _, h => absurd h (by simp)
  | [x], m + 1, _, _, _, _, h => absurd h (by simp)
  | x :: y :: l, m + 1, n', es', le, hl, h => by
    unfold fromW
    refine (SemBWP.of_semWP (wp_muxW (by omega) (hl y (by simp)) (hl x (by simp)))).step ?_
    intro w n₁ _ _ ⟨l₁, w₁, _, hw⟩
    refine (bwp_fromW hs (y :: l) m (by omega) (fun w m => Nat.lt_of_lt_of_le (hl w (List.mem_cons_of_mem _ m)) (by omega)) (by simpa using h)).step ?_
    intro r n₂ _ _ ⟨l₂, br, lr, hr⟩
    refine .pure fun _ _ _ => ⟨by omega, ?_, by simp [lr], fun i hi => ?_⟩
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · omega
      · exact br z hz
    · match i with
      | 0 =>
        show V w.id = _
        rw [hw]; cases (V s.id).getLsbD 0 <;> rfl
      | i + 1 =>
        show (vs V r).getD i 0#64 = _
        rw [hr i (by omega)]
        show _ = (V x.id :: vs V (y :: l)).getD (i + 1 + _) 0#64
        rw [show i + 1 + (if (V s.id).getLsbD 0 = true then 1 else 0) = (i + if (V s.id).getLsbD 0 = true then 1 else 0) + 1 by omega, List.getD_cons_succ]

theorem bwp_xorL : ∀ (xs ys : List (W .u64)) {n : Nat} {es : ESt}, Below xs n → Below ys n → xs.length ≤ ys.length →
    SemBWP mem sponge CallOk V g gVal n es (xorL xs ys) (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = ys.length ∧
      ∀ i, (vs V o).getD i 0#64 = (vs V xs).getD i 0#64 ^^^ (vs V ys).getD i 0#64)
  | [], ys, n, es, _, hy, _ => by unfold xorL; exact .pure fun _ _ _ => ⟨Nat.le_refl _, hy, rfl, fun i => by simp [vs]⟩
  | _ :: _, [], _, _, _, _, h => absurd h (by simp)
  | x :: xs, y :: ys, n, es, hx, hy, h => by
    unfold xorL
    refine (SemBWP.of_semWP (wp_xorW (hx x List.mem_cons_self) (hy y List.mem_cons_self))).step ?_
    intro z n₁ _ _ ⟨l₁, z₁, _, hz⟩
    refine (bwp_xorL xs ys (fun w m => Nat.lt_of_lt_of_le (hx w (List.mem_cons_of_mem _ m)) (by omega)) (fun w m => Nat.lt_of_lt_of_le (hy w (List.mem_cons_of_mem _ m)) (by omega)) (by simpa using h)).step ?_
    intro r n₂ _ _ ⟨l₂, br, lr, hr⟩
    refine .pure fun _ _ _ => ⟨by omega, ?_, by simp [lr], fun i => ?_⟩
    · intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · omega
      · exact br w hw
    · match i with
      | 0 => exact hz
      | i + 1 => exact hr i

/-! ## Shifts of a number of several words -/

theorem xor_disjoint (a b : Word) (h : a &&& b = 0#64) : a ^^^ b = a + b := by
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun v => v.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or]
  revert this
  cases a.getLsbD i <;> cases b.getLsbD i <;> simp

/-- A word that has the high bits of `x` below and the low bits of `y` above. -/
theorem across {k : Nat} (hk : 0 < k ∧ k < 64) (x y : Word) :
    ((x >>> k) ^^^ (y <<< (64 - k))).toNat = x.toNat / 2 ^ k + y.toNat % 2 ^ k * 2 ^ (64 - k) := by
  have two : 2 ^ k * 2 ^ (64 - k) = 18446744073709551616 := by rw [← Nat.pow_add, show k + (64 - k) = 64 by omega]
  have pk : 0 < 2 ^ k := Nat.two_pow_pos k
  have pj : 0 < 2 ^ (64 - k) := Nat.two_pow_pos _
  have dis : (x >>> k) &&& (y <<< (64 - k)) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h : i < 64 - k
    · simp [h]
    · rw [BitVec.getLsbD_of_ge x (k + i) (by omega)]; simp
  rw [xor_disjoint _ _ dis, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have e : y.toNat * 2 ^ (64 - k) % 2 ^ 64 = y.toNat % 2 ^ k * 2 ^ (64 - k) := by
    rw [show (2 : Nat) ^ 64 = 2 ^ k * 2 ^ (64 - k) by rw [two], Nat.mul_mod_mul_right]
  rw [e]
  apply Nat.mod_eq_of_lt
  have h₁ : x.toNat / 2 ^ k < 2 ^ (64 - k) := by
    rw [Nat.div_lt_iff_lt_mul pk, Nat.mul_comm, two]; exact x.isLt
  have h₂ : y.toNat % 2 ^ k + 1 ≤ 2 ^ k := Nat.mod_lt _ pk
  have h₃ := Nat.mul_le_mul_right (2 ^ (64 - k)) h₂
  rw [two, Nat.add_mul] at h₃
  show _ < 18446744073709551616
  omega

theorem valN_shift {k : Nat} (hk : 0 < k ∧ k < 64) (x : Word) (Y : Nat) (y : Word) (hy : Y % 18446744073709551616 = y.toNat) :
    (x.toNat + 18446744073709551616 * Y) / 2 ^ k = x.toNat / 2 ^ k + y.toNat % 2 ^ k * 2 ^ (64 - k) + 18446744073709551616 * (Y / 2 ^ k) := by
  have two : 2 ^ k * 2 ^ (64 - k) = 18446744073709551616 := by rw [← Nat.pow_add, show k + (64 - k) = 64 by omega]
  have pk : 0 < 2 ^ k := Nat.two_pow_pos k
  have e : y.toNat % 2 ^ k = Y % 2 ^ k := by
    rw [← hy, ← two, Nat.mod_mul_right_mod]
  rw [e, ← two, Nat.mul_assoc, Nat.add_mul_div_left _ _ pk, Nat.add_assoc]
  congr 1
  conv => lhs; rw [← Nat.mod_add_div Y (2 ^ k)]
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (64 - k)) (Y % 2 ^ k), Nat.mul_comm (2 ^ (64 - k)) (2 ^ k)]

theorem ofNat8 {k : Nat} (h : k < 256) : (UInt8.ofNat k).toNat = k := Dsig.Compiler.SlabKeccak.u8_toNat_ofNat k h

theorem valN_low (l : List Word) : valN l % 18446744073709551616 = (l.getD 0 0#64).toNat := by
  cases l with
  | nil => rfl
  | cons x l => simp only [valN, List.getD_cons_zero]; have := x.isLt; omega

theorem bwp_shiftL {k : Nat} (hk : 0 < k ∧ k < 64) : ∀ (l : List (W .u64)) {n : Nat} {es : ESt}, Below l n →
    SemBWP mem sponge CallOk V g gVal n es (shiftL k l) (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = l.length ∧ valN (vs V o) = valN (vs V l) / 2 ^ k)
  | [], _, _, _ => by unfold shiftL; exact .pure fun _ _ _ => ⟨Nat.le_refl _, below_nil, rfl, by simp [vs, valN]⟩
  | [x], n, es, hl => by
    unfold shiftL
    refine (SemBWP.of_semWP (wp_shrW (hl x List.mem_cons_self))).step ?_
    intro a n₁ _ _ ⟨l₁, a₁, _, ha⟩
    refine .pure fun _ _ _ => ⟨by omega, fun w hw => by rw [List.mem_singleton.1 hw]; exact a₁, rfl, ?_⟩
    have ha : V a.id = V x.id >>> k := by rw [ha, ofNat8 (by omega)]
    simp only [vs, List.map_cons, List.map_nil, valN, ha, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mul_zero, Nat.add_zero]
  | x :: y :: l, n, es, hl => by
    unfold shiftL
    refine (SemBWP.of_semWP (wp_shrW (hl x (by simp)))).step ?_
    intro a n₁ _ _ ⟨l₁, a₁, _, ha⟩
    refine (SemBWP.of_semWP (wp_shlW (Nat.lt_trans (hl y (by simp)) l₁))).step ?_
    intro b n₂ _ _ ⟨l₂, b₁, _, hb⟩
    refine (SemBWP.of_semWP (wp_xorW (by omega) b₁)).step ?_
    intro w n₃ _ _ ⟨l₃, w₁, _, hw⟩
    refine (bwp_shiftL hk (y :: l) (fun w m => Nat.lt_of_lt_of_le (hl w (List.mem_cons_of_mem _ m)) (by omega))).step ?_
    intro r n₄ _ _ ⟨l₄, br, lr, hr⟩
    refine .pure fun _ _ _ => ⟨by omega, ?_, by simp [lr], ?_⟩
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · omega
      · exact br z hz
    · have hw : V w.id = (V x.id >>> k) ^^^ (V y.id <<< (64 - k)) := by rw [hw, ha, hb, ofNat8 (by omega), ofNat8 (by omega)]
      show (V w.id).toNat + 18446744073709551616 * valN (vs V r) = ((V x.id).toNat + 18446744073709551616 * valN (vs V (y :: l))) / 2 ^ k
      rw [hw, across hk, hr, valN_shift hk _ _ (V y.id) (valN_low _)]

theorem bwp_lowW {k : Nat} (hk : 0 < k ∧ k < 64) {x : W .u64} (hx : x.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (lowW k x) (fun o n' _ => n < n' ∧ o.id < n' ∧ (V o.id).toNat = (V x.id).toNat % 2 ^ k) := by
  unfold lowW
  refine (SemBWP.of_semWP (wp_shlW hx)).step ?_
  intro a n₁ _ _ ⟨l₁, a₁, _, ha⟩
  refine (SemBWP.of_semWP (wp_shrW a₁)).weaken ?_
  intro b n₂ _ _ ⟨l₂, b₁, _, hb⟩
  refine ⟨by omega, b₁, ?_⟩
  have two : 2 ^ k * 2 ^ (64 - k) = 18446744073709551616 := by rw [← Nat.pow_add, show k + (64 - k) = 64 by omega]
  rw [hb, ha, ofNat8 (by omega), BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    show (2 : Nat) ^ 64 = 2 ^ k * 2 ^ (64 - k) by rw [two], Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-! ## Products and their reduction -/

theorem low_bits (x : Word) (k : Nat) : (x ^^^ ((x >>> k) <<< k)).toNat = x.toNat % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, BitVec.testBit_toNat, BitVec.testBit_toNat]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 64
  · by_cases h' : i < k
    · simp [h, h']
    · simp [h, h', show k + (i - k) = i by omega]
  · rw [BitVec.getLsbD_of_ge x i (by omega)]; simp [h]

theorem shl_nat (x : Word) (k m : Nat) (h : x.toNat * 2 ^ k < m) (le : m ≤ 18446744073709551616) : (x <<< k).toNat = x.toNat * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h le)

/-- What `foldW` makes of a number. -/
def foldN (x : Nat) : Nat := x % 8388608 + x / 8388608 * 8191

theorem foldN_mod (x : Nat) : foldN x % 8380417 = x % 8380417 := by unfold foldN; omega

theorem bwp_foldW {x : W .u64} (hx : x.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (foldW x) (fun o n' _ => n < n' ∧ o.id < n' ∧ (V o.id).toNat = foldN (V x.id).toNat) := by
  unfold foldW
  refine (SemBWP.of_semWP (wp_shrW hx)).step ?_
  intro hi n₁ _ _ ⟨l₁, hi₁, _, hhi⟩
  refine (SemBWP.of_semWP (wp_shlW hi₁)).step ?_
  intro up n₂ _ _ ⟨l₂, up₁, _, hup⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) up₁)).step ?_
  intro lo n₃ _ _ ⟨l₃, lo₁, _, hlo⟩
  refine (SemBWP.of_semWP (wp_shlW (by omega))).step ?_
  intro mid n₄ _ _ ⟨l₄, mid₁, _, hmid⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) mid₁)).step ?_
  intro a n₅ _ _ ⟨l₅, a₁, _, ha⟩
  refine (SemBWP.of_semWP (wp_subW a₁ (by omega))).weaken ?_
  intro o n₆ _ _ ⟨l₆, o₁, _, ho⟩
  refine ⟨by omega, o₁, ?_⟩
  have lx := (V x.id).isLt
  have ehi : (V hi.id).toNat = (V x.id).toNat / 8388608 := by rw [hhi, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have elo : (V lo.id).toNat = (V x.id).toNat % 8388608 := by rw [hlo, hup, hhi]; exact low_bits (V x.id) 23
  have emid : (V mid.id).toNat = (V x.id).toNat / 8388608 * 8192 := by
    rw [hmid]
    refine (shl_nat (V hi.id) 13 18446744073709551616 ?_ (Nat.le_refl _)).trans (by rw [ehi])
    rw [ehi]; show (V x.id).toNat / 8388608 * 8192 < _; omega
  have ea : (V a.id).toNat = (V x.id).toNat % 8388608 + (V x.id).toNat / 8388608 * 8192 := by
    rw [ha, BitVec.toNat_add, elo, emid]; exact Nat.mod_eq_of_lt (by omega)
  rw [ho, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ea, ehi]; omega), ea, ehi, foldN]
  omega

/-- The bound of what `redW` leaves, `2 ^ 24 + 2 ^ 14`. -/
theorem fold3_lt {x : Nat} (h : x < 9007199254740992) : foldN (foldN (foldN x)) < 16793600 := by
  have a : foldN x < 8796101410816 := by unfold foldN; omega
  have b : foldN (foldN x) < 8606711808 := by
    generalize foldN x = y at *
    unfold foldN; omega
  generalize foldN (foldN x) = y at *
  unfold foldN; omega

theorem bwp_redW {x : W .u64} (hx : x.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (redW x) (fun o n' _ => n < n' ∧ o.id < n' ∧ (V o.id).toNat = foldN (foldN (foldN (V x.id).toNat))) := by
  unfold redW
  refine (bwp_foldW hx).step ?_
  intro a n₁ _ _ ⟨l₁, a₁, ha⟩
  refine (bwp_foldW a₁).step ?_
  intro b n₂ _ _ ⟨l₂, b₁, hb⟩
  refine (bwp_foldW b₁).weaken ?_
  intro o n₃ _ _ ⟨l₃, o₁, ho⟩
  exact ⟨by omega, o₁, by rw [ho, hb, ha]⟩

theorem shl_word (v : Word) (k : Nat) : v <<< k = BitVec.ofNat 64 (v.toNat * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]

theorem bit_step (A k m v : Nat) : A / 2 ^ k % 2 ^ (m + 1) * 2 ^ k * v = A / 2 ^ k % 2 * (v * 2 ^ k) + A / 2 ^ (k + 1) % 2 ^ m * 2 ^ (k + 1) * v := by
  have e : A / 2 ^ k % 2 ^ (m + 1) = A / 2 ^ k % 2 + 2 * (A / 2 ^ (k + 1) % 2 ^ m) := by
    rw [Nat.pow_succ 2 k, ← Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mod_mul]
  rw [e, Nat.pow_succ 2 k]
  generalize A / 2 ^ k % 2 = b
  generalize A / (2 ^ k * 2) % 2 ^ m = r
  generalize 2 ^ k = p
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc b, Nat.mul_comm p v, Nat.mul_comm 2 r, Nat.mul_assoc r 2 p, Nat.mul_comm 2 p]

theorem bwp_timesW {a v : W .u64} (ha : a.id < n) (hv : v.id < n) : ∀ (m k : Nat) {n' : Nat} {es' : ESt} {acc : W .u64}, n ≤ n' → acc.id < n' → k + m ≤ 64 →
    SemBWP mem sponge CallOk V g gVal n' es' (timesW a v k m acc) (fun o n₂ _ => n' ≤ n₂ ∧ o.id < n₂ ∧
      V o.id = V acc.id + BitVec.ofNat 64 ((V a.id).toNat / 2 ^ k % 2 ^ m * 2 ^ k * (V v.id).toNat))
  | 0, k, n', es', acc, _, h, _ => by
    unfold timesW
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, h, by simp [Nat.mod_one]⟩
  | m + 1, k, n', es', acc, le, h, room => by
    unfold timesW
    refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
    intro s n₁ _ _ ⟨l₁, s₁, _, hs⟩
    refine (SemBWP.of_semWP (wp_bit0W s₁)).step ?_
    intro b n₂ _ _ ⟨l₂, b₁, _, hb⟩
    refine (SemBWP.of_semWP (wp_shlW (by omega))).step ?_
    intro y n₃ _ _ ⟨l₃, y₁, _, hy⟩
    refine (SemBWP.of_semWP (wp_addW (by omega) y₁)).step ?_
    intro t n₄ _ _ ⟨l₄, t₁, _, ht⟩
    refine (SemBWP.of_semWP (wp_muxW (by omega) t₁ (by omega))).step ?_
    intro acc' n₅ _ _ ⟨l₅, acc₁, _, hacc⟩
    refine (bwp_timesW ha hv m (k + 1) (by omega) acc₁ (by omega)).weaken ?_
    intro o n₆ _ _ ⟨l₆, o₁, ho⟩
    refine ⟨by omega, o₁, ?_⟩
    have e : V acc'.id = V acc.id + BitVec.ofNat 64 ((V a.id).toNat / 2 ^ k % 2 * ((V v.id).toNat * 2 ^ k)) := by
      rw [hacc, hb, hs, ofNat8 (by omega), maskOf_getLsbD_zero, BitVec.getLsbD, Nat.testBit_zero, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ht, hy, ofNat8 (by omega), shl_word]
      rcases Nat.mod_two_eq_zero_or_one ((V a.id).toNat / 2 ^ k) with z | z <;> simp [z]
    rw [ho, e, bit_step, BitVec.ofNat_add, BitVec.add_assoc]

/-- `a v` modulo `q`, for `a` of 25 bits and a product below `2 ^ 53`. -/
theorem bwp_mulRedW {zero a v : W .u64} (hz : zero.id < n) (z : V zero.id = 0#64) (ha : a.id < n) (hv : v.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (mulRedW zero a v) (fun o n' _ => n < n' ∧ o.id < n' ∧
      ((V a.id).toNat < 33554432 → (V a.id).toNat * (V v.id).toNat < 9007199254740992 →
        (V o.id).toNat < 16793600 ∧ (V o.id).toNat % 8380417 = (V a.id).toNat * (V v.id).toNat % 8380417)) := by
  unfold mulRedW
  refine (bwp_timesW ha hv 25 0 (Nat.le_refl _) hz (by decide)).step ?_
  intro x n₁ _ _ ⟨l₁, x₁, hx⟩
  refine (bwp_redW x₁).weaken ?_
  intro o n₂ _ _ ⟨l₂, o₁, ho⟩
  refine ⟨by omega, o₁, fun small prod => ?_⟩
  have e : (V x.id).toNat = (V a.id).toNat * (V v.id).toNat := by
    rw [hx, z, BitVec.zero_add, BitVec.toNat_ofNat, Nat.pow_zero, Nat.div_one, Nat.mul_one, Nat.mod_eq_of_lt (show (V a.id).toNat < 2 ^ 25 from small)]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le prod (by decide))
  rw [ho, e]
  exact ⟨fold3_lt prod, by rw [foldN_mod, foldN_mod, foldN_mod]⟩

/-! ## The next lane -/

theorem bwp_loopW {region : Word} {more : W .mask} {a0 a1 ret : W .u64} {carry : List (W .u64)} (hm : more.id < n) (h0 : a0.id < n) (h1 : a1.id < n)
    (hr : ret.id < n) (hc : Below carry n) (gT : gVal = true) :
    SemBWP mem sponge CallOk V g gVal n es (loopW region more a0 a1 carry ret) (fun o _ _ => ((V more.id).getLsbD 0 = false → V o.id = V ret.id) ∧
      ((V more.id).getLsbD 0 = true → ∃ f f', CallOk ⟨region, V a0.id, V a1.id, f, V o.id, f', 0#64, vs V carry⟩)) := by
  unfold loopW
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k n₁ _ _ ⟨l₁, k₁, _, hk⟩
  refine bwp_withGuard_bind (by omega) fun g' n₂ _ l₂ _ => ?_
  refine (bwp_callNextW (by omega) (by omega) (by omega) fun w m => Nat.lt_trans (hc w m) (by omega)).weaken ?_
  intro r n₃ _ _ ⟨l₃, r₁, hcall, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) r₁ (by omega))).weaken ?_
  intro o _ _ _ ⟨_, _, _, ho⟩
  constructor
  · intro f; rw [ho, f]; rfl
  · intro t
    have c := hcall (by rw [gT, t]; rfl)
    rw [hk] at c
    rw [show V o.id = V r.id by rw [ho, t]; rfl]
    exact ⟨_, _, c⟩

end

/-! ## Steps of a proof

`mstep o h` runs the next operation of a region's proof, whose result is `o`, with `h` for what is known of its value. `mfrag r o h` does so for a piece, by its rule `r`. -/

/-- A wire's index is below the bound. -/
macro "widx" : tactic => `(tactic| first | omega | (dsimp only [W.toConsPtr, W.toHashPtr, W.fromConsPtr, W.fromHashPtr]; omega))

open Lean Meta Elab Tactic in
elab "mstep" o:ident h:ident : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  unless tgt.isAppOfArity ``SemBWP 11 do throwError "mstep: not a program"
  let m := (tgt.getAppArgs)[9]!.consumeMData.headBeta
  unless m.isAppOfArity ``Bind.bind 6 do throwError "mstep: no operation left in{indentExpr m}"
  let some n := (m.getAppArgs)[4]!.consumeMData.getAppFn.constName? | throwError "mstep: head"
  -- (value, bound, log, what it is)
  let w (t : TSyntax `term) : TacticM Unit := do
    evalTactic (← `(tactic| refine (SemBWP.of_semWP $t).step ?_))
    evalTactic (← `(tactic| (intro $o _ _ _ ⟨_, _, _, $h⟩; (try dsimp only))))
  let a (t : TSyntax `term) : TacticM Unit := do
    evalTactic (← `(tactic| refine (SemBWP.of_semWP $t).step ?_))
    evalTactic (← `(tactic| (intro $o _ _ _ ⟨_, _, _, _, $h⟩; (try dsimp only))))
  let r (t : TSyntax `term) : TacticM Unit := do
    evalTactic (← `(tactic| refine (SemBWP.of_semWP $t).step ?_))
    evalTactic (← `(tactic| (intro _ _ _ _ ⟨_, _, $h⟩; (try dsimp only); try (replace $h := $h rfl))))
  if n == ``arg0W then a (← `(wp_arg0W _ (by widx)))
  else if n == ``arg1W then a (← `(wp_arg1W _ (by widx)))
  else if n == ``carryInW then a (← `(wp_carryInW _ _ (by widx)))
  else if n == ``constW then w (← `(wp_constW _))
  else if n == ``andW then w (← `(wp_andW (by widx) (by widx)))
  else if n == ``orW then w (← `(wp_orW (by widx) (by widx)))
  else if n == ``xorW then w (← `(wp_xorW (by widx) (by widx)))
  else if n == ``notW then w (← `(wp_notW (by widx)))
  else if n == ``shlW then w (← `(wp_shlW (by widx)))
  else if n == ``shrW then w (← `(wp_shrW (by widx)))
  else if n == ``addW then w (← `(wp_addW (by widx) (by widx)))
  else if n == ``subW then w (← `(wp_subW (by widx) (by widx)))
  else if n == ``addKW then w (← `(wp_addKW (by widx)))
  else if n == ``neZeroW then w (← `(wp_neZeroW (by widx)))
  else if n == ``bit0W then w (← `(wp_bit0W (by widx)))
  else if n == ``eqW then w (← `(wp_eqW (by widx) (by widx)))
  else if n == ``ltW then w (← `(wp_ltW (by widx) (by widx)))
  else if n == ``leW then w (← `(wp_leW (by widx) (by widx)))
  else if n == ``muxW then w (← `(wp_muxW (by widx) (by widx) (by widx)))
  else if n == ``trueW then w (← `(wp_trueW))
  else if n == ``falseW then w (← `(wp_falseW))
  else if n == ``requireW then r (← `(wp_requireW (by widx)))
  else if n == ``requireEqW then r (← `(wp_requireEqW (by widx) (by widx)))
  else if n == ``requireLtW then r (← `(wp_requireLtW (by widx) (by widx)))
  else if n == ``requireLeW then r (← `(wp_requireLeW (by widx) (by widx)))
  else if n == ``consReadW then
    evalTactic (← `(tactic| refine (bwp_consReadW (by widx)).step ?_))
    evalTactic (← `(tactic| (intro $o _ _ _ ⟨_, _, _, $h, _⟩; (try dsimp only); try (replace $h := $h rfl))))
  else throwError "mstep: {n}"

end PanZk.Zkvm.MlDsaBook
