-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.ToSlab

/-!
# Loads and stores of the circuit are the machine's

`MemIs G cs w M`: the memory `M` is `G` with the words `cs`, read in the witness `w`, in its input region. The words are
those of `Over.list`, a list in which a load reads (`list_getD`) and a store sets (`list_put`) a place. `loadF` gives
what `M` loads (`load_is`) and `storeF` the words of the memory that `M` stores (`store_is`).
-/

namespace SolanaLift.Surface.ToSlab
open Trjitt.Sbpf Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
open Dsig.Compiler.WRegion Dsig.Compiler.WRegion.Slab
open SolanaLift.Asm (Flat)

set_option autoImplicit false

abbrev noTables : Pub [] := fun _ h => nomatch h

/-! ## The words of the region -/

section
variable {B : List SlabLin} {O : Over}

theorem find_put (c : SlabLin) (k i : Nat) : ∀ O : Over, (O.put i c).find k = if i = k then some c else O.find k
  | [] => rfl
  | (j, d) :: l => by
    unfold Over.put
    split
    · rfl
    split
    · rename_i h
      subst h
      show (if j = k then some c else Over.find l k) = if j = k then some c else if j = k then some d else Over.find l k
      split <;> rfl
    · rename_i h
      show (if j = k then some d else (Over.put l i c).find k) = if i = k then some c else if j = k then some d else Over.find l k
      rw [find_put c k i l]
      by_cases e : j = k
      · rw [ite_eq_left e, ite_eq_right (fun x => h (e.trans x.symm)), ite_eq_left e]
      · rw [ite_eq_right e, ite_eq_right e]

theorem at_put (c : SlabLin) (k i : Nat) : (O.put i c).at B k = if i = k then c else O.at B k := by
  unfold Over.at
  rw [find_put]
  by_cases e : i = k
  · rw [ite_eq_left e, ite_eq_left e]
  · rw [ite_eq_right e, ite_eq_right e]

theorem list_length : (O.list B).length = B.length := by rw [Over.list, List.length_map, List.length_range]

theorem list_getD {i : Nat} (h : i < B.length) : (O.list B).getD i SlabLin.zero = O.at B i := by
  rw [Over.list, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl

theorem list_put (i : Nat) (c : SlabLin) : (O.put i c).list B = (O.list B).set i c := by
  apply List.ext_getElem (by rw [List.length_set, list_length, list_length])
  intro k h1 h2
  rw [list_length] at h1
  rw [List.getElem_set]
  simp only [Over.list, List.getElem_map, List.getElem_range, at_put]

theorem list_nil : Over.list B [] = B := by
  apply List.ext_getElem list_length
  intro k h1 h2
  simp only [Over.list, List.getElem_map, List.getElem_range]
  show B.getD k SlabLin.zero = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl

/-- Every place, inside the region or not, has a form over the first `n` words. -/
def OverB (B : List SlabLin) (n : Nat) (O : Over) : Prop := ∀ i, (O.at B i).Bounded n

theorem OverB.mono {m n : Nat} (h : OverB B m O) (hn : m ≤ n) : OverB B n O := fun i => lin_bounded_mono (h i) hn

theorem OverB.put {n : Nat} (h : OverB B n O) (i : Nat) {c : SlabLin} (hc : c.Bounded n) : OverB B n (O.put i c) := fun k => by
  rw [at_put]; split
  · exact hc
  · exact h k
end

/-- The bytes of a list of words. -/
def memOf (l : List (BitVec 64)) : ByteArray := bytesOf (fun i => l.getD i 0#64) l.length

private def memOfArray (l : List (BitVec 64)) : ByteArray :=
  let a := l.toArray
  bytesOf (fun i => a.getD i 0#64) a.size

@[csimp] private theorem memOf_eq_array : memOf = memOfArray := by
  funext l
  simp only [memOf, memOfArray, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getD_eq_getElem?_getD, List.size_toArray]

/-- `M` is `G` with these words in its input region. -/
def MemIs (G : GuestMem) (cs : List SlabLin) (w : Wit) (M : GuestMem) : Prop :=
  G.input.data.size = 8 * cs.length ∧ M = upI G (memOf (cs.map fun c => c.eval w))

def AllB (n : Nat) (cs : List SlabLin) : Prop := ∀ c ∈ cs, c.Bounded n

theorem AllB.mono {m n : Nat} {cs : List SlabLin} (h : AllB m cs) (hn : m ≤ n) : AllB n cs := fun c hc => lin_bounded_mono (h c hc) hn

theorem AllB.getD {n : Nat} {cs : List SlabLin} (h : AllB n cs) (i : Nat) : (cs.getD i SlabLin.zero).Bounded n := by
  rw [List.getD_eq_getElem?_getD]
  cases e : cs[i]? with
  | none => exact bounded_zero _
  | some c => exact h c (List.mem_of_getElem? e)

theorem AllB.set {n : Nat} {cs : List SlabLin} (h : AllB n cs) (i : Nat) {c : SlabLin} (hc : c.Bounded n) : AllB n (cs.set i c) :=
  fun x hx => (List.mem_or_eq_of_mem_set hx).elim (h x) fun e => e ▸ hc

theorem AllB.eval {n : Nat} {cs : List SlabLin} (h : AllB n cs) {w w' : Wit} (a : Slab.Agree n w w') :
    (cs.map fun c => c.eval w') = cs.map fun c => c.eval w := List.map_congr_left fun c hc => lin_congr (h c hc) a

theorem MemIs.congr {G : GuestMem} {n : Nat} {cs : List SlabLin} (h : AllB n cs) {w w' : Wit} (a : Slab.Agree n w w') {M : GuestMem}
    (m : MemIs G cs w M) : MemIs G cs w' M := ⟨m.1, by rw [h.eval a]; exact m.2⟩

theorem OverB.all {n : Nat} {B : List SlabLin} {O : Over} (h : OverB B n O) : AllB n (O.list B) := fun c hc => by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc; exact h i

theorem memOf_size (l : List (BitVec 64)) : (memOf l).size = 8 * l.length := bytesOf_size _ _

theorem getD_eval (cs : List SlabLin) (w : Wit) (i : Nat) : (cs.map fun c => c.eval w).getD i 0#64 = (cs.getD i SlabLin.zero).eval w := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases cs[i]? <;> rfl

theorem MemIs.flat {G : GuestMem} (F : Flat G) {cs : List SlabLin} {w : Wit} {M : GuestMem} (m : MemIs G cs w M) :
    Flat M ∧ M.input.data = memOf (cs.map fun c => c.eval w) := by
  rw [m.2]
  exact ⟨upI_flat F (by rw [memOf_size, List.length_map, m.1]), dII _ _⟩

/-! ## Runs of bits -/

theorem pick_bit {rot start n : Nat} (hr : rot < 64) (hs : start < 64) (h0 : 0 < n) (hn : n ≤ 64) (x : BitVec 64) (k : Nat) (hk : k < 64) :
    ((pick rot start n).eval x).getLsbD k = (decide ((k + 64 - start) % 64 < n) && x.getLsbD ((k + rot) % 64)) := by
  rw [SlabShiftOp.getLsbD_eval _ _ _ hk]
  unfold pick
  simp only [SlabShiftOp.src, MaskCode.bit, MaskCode.period, Fin.val_zero, Nat.add_zero, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs,
    Nat.mod_eq_of_lt (show n - 1 < 64 by omega), show ((6 : Fin 7) : Nat) = 6 from rfl, Nat.reducePow, Nat.min_eq_left (show k ≤ 63 by omega)]
  by_cases c : (k + 64 - start) % 64 < n
  · rw [decide_eq_true (show (k + 64 - start) % 64 ≤ n - 1 by omega), decide_eq_true c]
    rfl
  · rw [decide_eq_false (show ¬ (k + 64 - start) % 64 ≤ n - 1 by omega), decide_eq_false c]
    rfl

variable {s : St}

theorem loadF_yields (hi : s.Inv []) {B : List SlabLin} {O : Over} (hO : OverB B s.next O) (w : MemWidth) {o : Nat} (ho : o + len w ≤ 8 * B.length) :
    Yields [] s (loadF B O w o s) fun v => (rd (memOf ((O.list B).map fun c => c.eval v)) w o).toBitVec := by
  have hc := hO.all
  have at_ : ∀ i, i < B.length → O.at B i = (O.list B).getD i SlabLin.zero := fun i h => (list_getD h).symm
  rw [← list_length (O := O)] at ho at_
  have l1 := (len_pos w).1
  have l2 := (len_pos w).2
  have goal_ : ∀ (v : Wit) (k : Nat), k < 64 → (rd (memOf ((O.list B).map fun c => c.eval v)) w o).toBitVec.getLsbD k =
      (decide (k < 8 * len w) && (((O.list B).getD ((8 * o + k) / 64) SlabLin.zero).eval v).getLsbD ((8 * o + k) % 64)) := fun v k hk => by
    rw [memOf, rd_bytesOf _ w (by rw [List.length_map]; exact ho) k hk, bitAt, getD_eval]
  unfold loadF
  dsimp only
  rw [at_ (o / 8) (by omega)]
  generalize O.list B = cs at hc ho goal_ at_ ⊢
  generalize len w = L at l1 l2 ho goal_ ⊢
  split
  · rename_i e
    refine .same hi (hc.getD _) fun v => ?_
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [goal_ v k hk, decide_eq_true (by omega), Bool.true_and, show (8 * o + k) / 64 = o / 8 by omega, show (8 * o + k) % 64 = k by omega]
  rename_i e
  obtain ⟨h1, h2⟩ := shiftF_yields noTables hi (pick (8 * (o % 8)) 0 (min (8 * L) (64 - 8 * (o % 8)))) (hc.getD (o / 8))
  split
  · rename_i f
    refine ⟨h1.weaken (fun _ _ h => h) fun v _ a => a.trans ?_, h2⟩
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    dsimp only
    rw [goal_ v k hk, pick_bit (by omega) (by decide) (by omega) (by omega) _ _ hk]
    by_cases d : k < 8 * L
    · rw [decide_eq_true (by omega), decide_eq_true d, show (8 * o + k) / 64 = o / 8 by omega, show (8 * o + k) % 64 = (k + 8 * (o % 8)) % 64 by omega]
    · rw [decide_eq_false (by omega), decide_eq_false d, Bool.false_and, Bool.false_and]
  · rename_i f
    rw [at_ (o / 8 + 1) (by omega)]
    obtain ⟨h3, h4⟩ := shiftF_yields noTables h1.inv (pick (8 * (o % 8)) (64 - 8 * (o % 8)) (8 * (o % 8) + 8 * L - 64))
      (lin_bounded_mono (hc.getD (o / 8 + 1)) h1.le)
    obtain ⟨h5, h6⟩ := tidy_yields noTables h3.inv (bounded_xorF (lin_bounded_mono h2 h3.le) h4)
    refine ⟨(h1.andThen h3 fun w a b => And.intro a b).andThen h5 fun v a b => b.trans ?_, h6⟩
    obtain ⟨a1, a2⟩ := a
    dsimp only at a1 a2 ⊢
    rw [xorF_eval, a1, a2]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [goal_ v k hk, BitVec.getLsbD_xor, pick_bit (by omega) (by decide) (by omega) (by omega) _ _ hk, pick_bit (by omega) (by omega) (by omega) (by omega) _ _ hk]
    by_cases d : k < 64 - 8 * (o % 8)
    · rw [decide_eq_true (by omega), decide_eq_false (by omega), decide_eq_true (by omega), show (8 * o + k) / 64 = o / 8 by omega,
        show (8 * o + k) % 64 = (k + 8 * (o % 8)) % 64 by omega, Bool.false_and, Bool.xor_false]
    · by_cases d' : k < 8 * L
      · rw [decide_eq_false (by omega), decide_eq_true (by omega), decide_eq_true d', show (8 * o + k) / 64 = o / 8 + 1 by omega,
          show (8 * o + k) % 64 = (k + 8 * (o % 8)) % 64 by omega, Bool.false_and, Bool.false_xor]
      · rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false d', Bool.false_and, Bool.false_and, Bool.false_and, Bool.xor_false]

theorem putF_yields (hi : s.Inv []) {c v : SlabLin} (hc : c.Bounded s.next) (hv : v.Bounded s.next) {rot start n : Nat}
    (hr : rot < 64) (h0 : 0 < n) (hn : start + n ≤ 64) (hf : n = 64 → rot = 0) (g : BitVec 64 → BitVec 64 → BitVec 64)
    (hg : ∀ c v k, k < 64 → (g c v).getLsbD k = if start ≤ k ∧ k < start + n then v.getLsbD ((k + rot) % 64) else c.getLsbD k) :
    Yields [] s (putF c v rot start n s) fun w => g (c.eval w) (v.eval w) := by
  unfold putF
  split
  · rename_i e
    subst e
    have r0 := hf rfl
    subst r0
    refine .same hi hv fun w => ?_
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [hg _ _ k hk, ite_eq_left (by omega), Nat.add_zero, Nat.mod_eq_of_lt hk]
  · rename_i e
    dsimp only
    obtain ⟨h1, h2⟩ := shiftF_yields noTables hi (pick 0 ((start + n) % 64) (64 - n)) hc
    obtain ⟨h3, h4⟩ := shiftF_yields noTables h1.inv (pick rot start n) (lin_bounded_mono hv h1.le)
    obtain ⟨h5, h6⟩ := tidy_yields noTables h3.inv (bounded_xorF (lin_bounded_mono h2 h3.le) h4)
    refine ⟨(h1.andThen h3 fun w a b => And.intro a b).andThen h5 fun w a b => b.trans ?_, h6⟩
    obtain ⟨a1, a2⟩ := a
    dsimp only at a1 a2 ⊢
    rw [xorF_eval, a1, a2]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_xor, pick_bit (by decide) (Nat.mod_lt _ (by decide)) (by omega) (by omega) _ _ hk,
      pick_bit hr (by omega) h0 (by omega) _ _ hk, hg _ _ k hk, show (k + 0) % 64 = k from Nat.mod_eq_of_lt hk]
    by_cases d : start ≤ k ∧ k < start + n
    · rw [ite_eq_left d, decide_eq_false (by omega), decide_eq_true (by omega)]
      simp
    · rw [ite_eq_right d, decide_eq_true (by omega), decide_eq_false (by omega)]
      simp

/-- The word with bits `start .. start + n - 1` replaced. -/
def put (rot start n : Nat) (c v : BitVec 64) : BitVec 64 :=
  (BitVec.ofBoolListLE ((List.range 64).map fun k => if start ≤ k ∧ k < start + n then v.getLsbD ((k + rot) % 64) else c.getLsbD k)).cast (by simp)

theorem put_bit (rot start n : Nat) (c v : BitVec 64) (k : Nat) (hk : k < 64) :
    (put rot start n c v).getLsbD k = if start ≤ k ∧ k < start + n then v.getLsbD ((k + rot) % 64) else c.getLsbD k := by
  unfold put
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp [hk, List.getD_eq_getElem?_getD]

/-- The bits of a list of words, one word changed. -/
theorem bitAt_set (l : List (BitVec 64)) (c : Nat) (x : BitVec 64) (hc : c < l.length) (i : Nat) :
    bitAt (fun i => (l.set c x).getD i 0#64) i = if i / 64 = c then x.getLsbD (i % 64) else bitAt (fun i => l.getD i 0#64) i := by
  unfold bitAt
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : c = i / 64
  · subst e
    simp [hc]
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e), List.getD_eq_getElem?_getD]

theorem set_eval (cs : List SlabLin) (z : Wit) (i : Nat) (c : SlabLin) :
    ((cs.set i c).map fun c => c.eval z) = (cs.map fun c => c.eval z).set i (c.eval z) := List.map_set ..

theorem storeF_spec (hi : s.Inv []) {B : List SlabLin} {O : Over} (hO : OverB B s.next O) (w : MemWidth) {o : Nat} (ho : o + len w ≤ 8 * B.length)
    {v : SlabLin} (hv : v.Bounded s.next) :
    Ext [] s (storeF B O w o v s).2 (fun _ => True) (fun z =>
        memOf (((storeF B O w o v s).1.list B).map fun c => c.eval z) = writeBytesLE (memOf ((O.list B).map fun c => c.eval z)) o w (.ofBitVec (v.eval z))) ∧
      OverB B (storeF B O w o v s).2.next (storeF B O w o v s).1 := by
  have hc := hO.all
  obtain ⟨cs, hcs⟩ : ∃ cs, cs = O.list B := ⟨_, rfl⟩
  have hl : cs.length = B.length := by rw [hcs, list_length]
  rw [← hcs] at hc ⊢
  rw [← hl] at ho
  have l1 := (len_pos w).1
  have l2 := (len_pos w).2
  -- what the words after the store have to be
  have goal_ : ∀ (z : Wit) (l' : List (BitVec 64)), l'.length = cs.length →
      (∀ i, i < 64 * cs.length → bitAt (fun i => l'.getD i 0#64) i = if 8 * o ≤ i ∧ i < 8 * (o + len w) then (v.eval z).getLsbD (i - 8 * o)
        else bitAt (fun i => (cs.map fun c => c.eval z).getD i 0#64) i) →
      memOf l' = writeBytesLE (memOf (cs.map fun c => c.eval z)) o w (.ofBitVec (v.eval z)) := fun z l' hl h => by
    have e := wr_bytesOf (f := fun i => (cs.map fun c => c.eval z).getD i 0#64) (g := fun i => l'.getD i 0#64) (n := cs.length) w (.ofBitVec (v.eval z)) ho h
    rw [memOf, memOf, hl, List.length_map]
    exact e.symm
  unfold storeF
  dsimp only
  generalize len w = L at l1 l2 ho goal_ ⊢
  have hcl : o / 8 < cs.length := by omega
  rw [show O.at B (o / 8) = cs.getD (o / 8) SlabLin.zero by rw [hcs, list_getD (by omega)]]
  obtain ⟨h1, h2⟩ := putF_yields hi (hc.getD (o / 8)) hv (rot := (64 - 8 * (o % 8)) % 64) (start := 8 * (o % 8)) (n := min (8 * L) (64 - 8 * (o % 8)))
    (Nat.mod_lt _ (by decide)) (by omega) (by omega) (fun _ => by omega) (put ((64 - 8 * (o % 8)) % 64) (8 * (o % 8)) (min (8 * L) (64 - 8 * (o % 8))))
    fun c v k hk => put_bit _ _ _ c v k hk
  split
  · rename_i f
    refine ⟨h1.weaken (fun _ _ h => h) fun z _ a => ?_, (hO.mono h1.le).put _ h2⟩
    rw [list_put, ← hcs]
    refine goal_ z _ (by simp) fun i hil => ?_
    dsimp only at a
    rw [set_eval, bitAt_set _ _ _ (by rw [List.length_map]; exact hcl), a, put_bit _ _ _ _ _ _ (Nat.mod_lt _ (by decide))]
    by_cases d : i / 64 = o / 8
    · rw [ite_eq_left d]
      by_cases e : 8 * o ≤ i ∧ i < 8 * (o + L)
      · rw [ite_eq_left e, ite_eq_left (by omega), show (i % 64 + (64 - 8 * (o % 8)) % 64) % 64 = i - 8 * o by omega]
      · rw [ite_eq_right e, ite_eq_right (by omega), bitAt, getD_eval, d]
    · rw [ite_eq_right d, ite_eq_right (by omega)]
  · rename_i f
    have b1 := (hc.mono h1.le).set (o / 8) h2
    have o1 := (hO.mono h1.le).put (o / 8) h2
    rw [show ∀ c, (O.put (o / 8) c).at B (o / 8 + 1) = (cs.set (o / 8) c).getD (o / 8 + 1) SlabLin.zero from fun c => by
      rw [hcs, ← list_put, list_getD (by omega)]]
    obtain ⟨h3, h4⟩ := putF_yields h1.inv (b1.getD (o / 8 + 1)) (lin_bounded_mono hv h1.le) (rot := 64 - 8 * (o % 8)) (start := 0) (n := 8 * (o % 8) + 8 * L - 64)
      (by omega) (by omega) (by omega) (fun _ => by omega) (put (64 - 8 * (o % 8)) 0 (8 * (o % 8) + 8 * L - 64)) fun c v k hk => put_bit _ _ _ c v k hk
    refine ⟨h1.andThen h3 fun z a b => ?_, (o1.mono h3.le).put _ h4⟩
    rw [list_put, list_put, ← hcs]
    refine goal_ z _ (by simp) fun i hil => ?_
    dsimp only at a b
    rw [set_eval, bitAt_set _ _ _ (by rw [List.length_map, List.length_set]; omega), b, put_bit _ _ _ _ _ _ (Nat.mod_lt _ (by decide))]
    have first : bitAt (fun j => ((cs.set (o / 8) (putF (cs.getD (o / 8) SlabLin.zero) v ((64 - 8 * (o % 8)) % 64) (8 * (o % 8)) (min (8 * L) (64 - 8 * (o % 8))) s).1).map fun c => c.eval z).getD j 0#64) i =
        if i / 64 = o / 8 then (if 8 * (o % 8) ≤ i % 64 then (v.eval z).getLsbD (i - 8 * o) else bitAt (fun j => (cs.map fun c => c.eval z).getD j 0#64) i)
        else bitAt (fun j => (cs.map fun c => c.eval z).getD j 0#64) i := by
      rw [set_eval, bitAt_set _ _ _ (by rw [List.length_map]; exact hcl), a, put_bit _ _ _ _ _ _ (Nat.mod_lt _ (by decide))]
      by_cases d : i / 64 = o / 8
      · rw [ite_eq_left d, ite_eq_left d]
        by_cases e : 8 * (o % 8) ≤ i % 64
        · rw [ite_eq_left e, ite_eq_left (by omega), show (i % 64 + (64 - 8 * (o % 8)) % 64) % 64 = i - 8 * o by omega]
        · rw [ite_eq_right e, ite_eq_right (by omega), bitAt, getD_eval, d]
      · rw [ite_eq_right d, ite_eq_right d]
    by_cases d : i / 64 = o / 8 + 1
    · rw [ite_eq_left d]
      by_cases e : 8 * o ≤ i ∧ i < 8 * (o + L)
      · rw [ite_eq_left e, ite_eq_left (by omega), show (i % 64 + (64 - 8 * (o % 8))) % 64 = i - 8 * o by omega]
      · rw [ite_eq_right e, ite_eq_right (by omega)]
        rw [ite_eq_right (by omega)] at first
        rw [← first, bitAt, getD_eval, d]
    · rw [ite_eq_right d, first]
      by_cases e : i / 64 = o / 8
      · rw [ite_eq_left e]
        by_cases k : 8 * (o % 8) ≤ i % 64
        · rw [ite_eq_left k, ite_eq_left (by omega)]
        · rw [ite_eq_right k, ite_eq_right (by omega)]
      · rw [ite_eq_right e, ite_eq_right (by omega)]

theorem load_is {G : GuestMem} (F : Flat G) {cs : List SlabLin} {z : Wit} {M : GuestMem} (m : MemIs G cs z M) (w : MemWidth) {a : UInt64}
    (h1 : 0x400000000 ≤ a.toNat) (h2 : a.toNat - 0x400000000 + len w ≤ 8 * cs.length) :
    M.load w a = some (rd (memOf (cs.map fun c => c.eval z)) w (a.toNat - 0x400000000)) := by
  obtain ⟨f, e⟩ := m.flat F
  rw [load_I f (by rw [inI, oI_eq, e, memOf_size, List.length_map]; exact ⟨h1, h2⟩), e, oI_eq]

theorem store_is {G : GuestMem} (F : Flat G) {cs cs' : List SlabLin} {z : Wit} {M : GuestMem} (m : MemIs G cs z M) (w : MemWidth) {a : UInt64} (v : UInt64)
    (h1 : 0x400000000 ≤ a.toNat) (h2 : a.toNat - 0x400000000 + len w ≤ 8 * cs.length) (hl : cs'.length = cs.length)
    (hm : memOf (cs'.map fun c => c.eval z) = writeBytesLE (memOf (cs.map fun c => c.eval z)) (a.toNat - 0x400000000) w v) :
    ∃ M', M.store w a v = some M' ∧ MemIs G cs' z M' := by
  obtain ⟨f, e⟩ := m.flat F
  refine ⟨_, store_I f v (by rw [inI, oI_eq, e, memOf_size, List.length_map]; exact ⟨h1, h2⟩), by rw [hl]; exact m.1, ?_⟩
  rw [e, oI_eq, ← hm, m.2, upII]

end SolanaLift.Surface.ToSlab
