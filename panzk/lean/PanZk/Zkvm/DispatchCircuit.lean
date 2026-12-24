-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DispatchShares
import PanZk.Pool.Pool5SpendSlabEmit

/-!
# The two circuits of a dispatch

`planCircuit S P`: a provider's, for `T` periods, `B` buses and values in `P` pieces. Public are the epoch and the provider's place, the prices, the digest of its plant,
a note's asset and commitment, and the digests of its pieces. A satisfying trace (`planCircuit_sound`) has a plant of that digest; a plan it can run; a bound on what any
of its plans could cost at the prices, and how far this one is from it (`Part`); a note of that commitment with what the plan is paid; and pieces of those digests that
add up to its values: a word for each period and five buses, and how far it is from its bound.

`sumCircuit c m`: a custodian's, for one piece of up to `m` providers. Public are the digests of the piece, one provider after the other, and the sum
(`sumCircuit_sound`). It is one uniform block, so its size does not grow with `m`.
-/

namespace PanZk.Zkvm.SolanaSquared.ShieldedDispatch

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak (le8 turboShake256Block50 emitTurboShake12Commit commitPubWords turboShake12Commit_sound)
open PanZk.Bushel.UnimodularClearing (sumGoods sumGoods_congr)
open PanZk.Pool.PoolSpend (poolDomain)
open PanZk.Pool.Pool5Spend (note5Tag note5Words note5Commit)

set_option autoImplicit false

/-! ## Gadgets -/

/-- One block of a seal, with its fifty bytes as seven words. -/
def seal50W {n : Nat} (pfx : List UInt8) (msg : WVec n) (domain : UInt8) : SlabM (WVec 7) :=
  ⟨fun s =>
    (⟨(commitPubWords s.nextWord).map WWord.mk, rfl⟩,
      { s with nextWord := s.nextWord + 326, rowsRev := (emitTurboShake12Commit s.nextWord pfx msg.indices domain).reverse ++ s.rowsRev }),
   fun _ => ⟨by simp, fun _ h => List.mem_append_right _ h, ⟨[], by simp⟩, fun _ h => h⟩⟩

theorem seal50W_sound (w : Nat → Word) {n : Nat} (pfx : List UInt8) (msg : WVec n) (domain : UInt8) :
    SlabSound w (seal50W pfx msg domain) fun d => d.vals w = turboShake256Block50 (pfx ++ (msg.vals w).flatMap le8) domain := ⟨by
  intro s sat
  have rows : ∀ r ∈ emitTurboShake12Commit s.nextWord pfx msg.indices domain, r.Sat w :=
    fun r hr => sat.1 r (List.mem_append_left _ (List.mem_reverse.2 hr))
  have h := turboShake12Commit_sound s.nextWord pfx msg.indices domain w rows
  rw [WVec.map_indices] at h
  rw [← h]
  simp [seal50W, WVec.vals, WWord.val, List.map_map, Function.comp_def]⟩

/-- A circuit of a builder, with the public words its result names. -/
def circuitOf {α : Type} (m : SlabM α) (pub : α → List Nat) : SlabCircuit :=
  { (m.run SlabSt.empty).2.toCircuit with pubIoWords := pub (m.run SlabSt.empty).1 }

theorem circuitOf_sound {α : Type} {m : SlabM α} {pub : α → List Nat} {w : Nat → Word} {P : α → Prop} (sound : SlabSound w m P) {pubIo : List Word}
    (sat : (circuitOf m pub).Sat pubIo w) : pubIo = (pub (m.run SlabSt.empty).1).map w ∧ P (m.run SlabSt.empty).1 := by
  obtain ⟨io, ands, muls, _⟩ := (sat_iff_pubIo _ _ _).1 sat
  exact ⟨io, sound.hold _ ((toCircuit_rows_iff w _).1 ⟨ands, muls⟩)⟩

def nth {n : Nat} (v : WVec n) (k : Nat) : WWord := v.words.getD k ⟨0⟩

theorem nth_val {n : Nat} (v : WVec n) (w : Nat → Word) {k : Nat} (hk : k < n) : (nth v k).val w = (v.vals w).getD k 0#64 := by
  have h : k < v.words.length := by rw [v.len_eq]; exact hk
  simp [nth, WVec.vals, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- The `len` words from `off` on. -/
def slice {n : Nat} (v : WVec n) (off len : Nat) : WVec len := ⟨(List.range len).map fun j => nth v (off + j), by simp⟩

theorem slice_vals {n : Nat} (v : WVec n) (off len : Nat) (w : Nat → Word) :
    (slice v off len).vals w = (List.range len).map fun j => (nth v (off + j)).val w := by
  simp [slice, WVec.vals, List.map_map, Function.comp_def]

/-- All bits, or none. -/
def ones (c : Bool) : Word := if c then BitVec.allOnes 64 else 0#64

theorem ones_and (c : Bool) (x : Word) : ones c &&& x = if c then x else 0#64 := by
  cases c with
  | false => simp [ones]
  | true => simp only [ones, ite_true]; exact BitVec.allOnes_and

theorem srl_eval (x : WWord) (w : Nat → Word) {b : Nat} (hb : b < 64) : (x.shift (.srl (UInt8.ofNat b))).eval w = x.val w >>> b := by
  have hu : (UInt8.ofNat b).toNat = b := Dsig.Compiler.SlabKeccak.u8_toNat_ofNat b (by omega)
  rw [WWord.eval_shift, eval_srl _ _ (by omega), hu]

theorem sll_eval (x : WWord) (w : Nat → Word) {b : Nat} (hb : b < 64) : (x.shift (.sll (UInt8.ofNat b))).eval w = x.val w <<< b := by
  have hu : (UInt8.ofNat b).toNat = b := Dsig.Compiler.SlabKeccak.u8_toNat_ofNat b (by omega)
  rw [WWord.eval_shift, eval_sll _ _ (by omega), hu]

/-- Bit `b` of a word, as all bits or none. -/
def bitMaskW (x : WWord) (b : Nat) : SlabM WWord := do
  let m ← allocPrivWord
  assertBoolW m
  emitRow ⟨m.lin.xor (x.shift (.srl (UInt8.ofNat b))), SlabLin.const 1#64, SlabLin.zero⟩
  return m

theorem bitMaskW_sound (w : Nat → Word) (x : WWord) {b : Nat} (hb : b < 64) :
    SlabSound w (bitMaskW x b) fun m => m.val w = ones ((x.val w).getLsbD b) := by
  unfold bitMaskW
  apply (allocPrivWord_sound w).step; intro m _
  apply (assertBoolW_sound w m).step; intro _ hm
  apply (emitRow_sound w _).step; intro _ h
  refine SlabSound.pure w m ?_
  simp only [SlabAndRow.Sat, eval_xor, WWord.eval_lin, srl_eval x w hb, eval_const, eval_zero, BitVec.xor_zero] at h
  have bit := congrArg (fun z : Word => z.getLsbD 0) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, Nat.add_zero, BitVec.getLsbD_zero] at bit
  have one : (1#64 : Word).getLsbD 0 = true := by decide
  rw [one, Bool.and_true] at bit
  rcases hm with hm | hm <;> rw [hm] at bit ⊢
  · have : (x.val w).getLsbD b = false := by simpa using bit
    rw [this]; rfl
  · have : (x.val w).getLsbD b = true := by simpa using bit
    rw [this]; rfl

/-- `x` where the mask has all bits, and otherwise `y`. -/
def muxW (m : WWord) (x y : SlabLin) : SlabM WWord := do
  let d ← allocPrivWord
  emitRow ⟨m.lin, x.xor y, d.lin.xor y⟩
  return d

theorem muxW_sound (w : Nat → Word) {m : WWord} {c : Bool} (hm : m.val w = ones c) (x y : SlabLin) :
    SlabSound w (muxW m x y) fun d => d.val w = if c then x.eval w else y.eval w := by
  unfold muxW
  apply (allocPrivWord_sound w).step; intro d _
  apply (emitRow_sound w _).step; intro _ h
  refine SlabSound.pure w d ?_
  simp only [SlabAndRow.Sat, eval_xor, WWord.eval_lin, hm, ones_and, BitVec.xor_eq_zero_iff] at h
  cases c
  · simp only [Bool.false_eq_true, ite_false] at h ⊢
    exact BitVec.xor_eq_zero_iff.1 h.symm
  · simp only [ite_true] at h ⊢
    have := congrArg (· ^^^ y.eval w) h
    simpa [BitVec.xor_assoc] using this.symm

def andW (a b : SlabLin) : SlabM WWord := do
  let d ← allocPrivWord
  emitRow ⟨a, b, d.lin⟩
  return d

theorem andW_sound (w : Nat → Word) (a b : SlabLin) : SlabSound w (andW a b) fun d => d.val w = a.eval w &&& b.eval w := by
  unfold andW
  apply (allocPrivWord_sound w).step; intro d _
  apply (emitRow_sound w _).step; intro _ h
  refine SlabSound.pure w d ?_
  simp only [SlabAndRow.Sat, WWord.eval_lin, BitVec.xor_eq_zero_iff] at h
  exact h.symm

/-- `a + b` modulo `2 ^ 64`. -/
def addModW (a b : WWord) : SlabM WWord := do
  let c ← allocPrivWord
  let s ← allocPrivWord
  emitRow (carryRow a.lin b.lin SlabLin.zero c.idx)
  emitRow (SlabAndRow.eqLin s.lin ((a.lin.xor b.lin).xor (sl1 c.idx)))
  return s

theorem addModW_sound (w : Nat → Word) (a b : WWord) : SlabSound w (addModW a b) fun s => s.val w = a.val w + b.val w := by
  unfold addModW
  apply (allocPrivWord_sound w).step; intro c _
  apply (allocPrivWord_sound w).step; intro s _
  apply (emitRow_sound w _).step; intro _ hc
  apply (emitRow_sound w _).step; intro _ hs
  refine SlabSound.pure w s ?_
  have h := (carryRow_spec (by rw [eval_zero]; exact zero_bits) hc).2
  simp only [WWord.eval_lin, eval_zero, BitVec.xor_zero, BitVec.getLsbD_zero, Bool.toNat_false, Nat.add_zero] at h
  rw [eqLin_sat_iff] at hs
  simp only [WWord.eval_lin, eval_xor, eval_sl1] at hs
  apply BitVec.eq_of_toNat_eq
  rw [hs, h, BitVec.toNat_add]

/-- Of `k` masks the one numbered `l` has all bits, and the others none. -/
def Hot (w : Nat → Word) (h : List WWord) (k l : Nat) : Prop := h.length = k ∧ l < k ∧ ∀ i < k, (h.getD i ⟨0⟩).val w = ones (decide (i = l))

theorem getD_snoc {α : Type} {l : List α} {x d : α} {k i : Nat} (len : l.length = k) (hi : i < k + 1) :
    (l ++ [x]).getD i d = if i = k then x else l.getD i d := by
  subst len
  by_cases e : i = l.length
  · subst e; simp [List.getD_eq_getElem?_getD]
  · rw [ite_eq_right e, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]

def hotStep (_ : Nat) (st : WWord × List WWord) : SlabM (WWord × List WWord) := do
  let m ← allocPrivWord
  assertBoolW m
  emitRow ⟨m.lin, st.1.lin, SlabLin.zero⟩
  let a ← allocPrivWord
  emitRow (SlabAndRow.eqLin a.lin (st.1.lin.xor m.lin))
  return (a, st.2 ++ [m])

/-- A secret choice of one of `k`. -/
def oneHotW (zero : WWord) (k : Nat) : SlabM (List WWord) := do
  let st ← foldRangeM k (zero, []) hotStep
  assertEqConstW st.1 (BitVec.allOnes 64)
  return st.2

theorem oneHotW_sound {w : Nat → Word} {zero : WWord} (hz : zero.val w = 0#64) (k : Nat) :
    SlabSound w (oneHotW zero k) fun h => ∃ l, Hot w h k l := by
  unfold oneHotW
  let Inv (i : Nat) (st : WWord × List WWord) : Prop := st.2.length = i ∧
    ((st.1.val w = 0#64 ∧ ∀ j < i, (st.2.getD j ⟨0⟩).val w = 0#64) ∨
      ∃ l < i, st.1.val w = BitVec.allOnes 64 ∧ ∀ j < i, (st.2.getD j ⟨0⟩).val w = ones (decide (j = l)))
  apply (foldRangeM_sound (w := w) k (zero, []) hotStep Inv ⟨rfl, .inl ⟨hz, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩ fun i st _ inv => ?_).step
  · intro st inv
    apply (assertEqConstW_sound w _ _).step; intro _ all
    refine SlabSound.pure w _ ?_
    obtain ⟨len, ⟨none, _⟩ | ⟨l, hl, _, each⟩⟩ := inv
    · rw [none] at all; exact absurd all (by decide)
    · exact ⟨l, len, hl, each⟩
  · obtain ⟨len, inv⟩ := inv
    unfold hotStep
    apply (allocPrivWord_sound w).step; intro m _
    apply (assertBoolW_sound w m).step; intro _ hm
    apply (emitRow_sound w _).step; intro _ apart
    apply (allocPrivWord_sound w).step; intro a _
    apply (emitRow_sound w _).step; intro _ ha
    refine SlabSound.pure w _ ⟨by simp [len], ?_⟩
    simp only [SlabAndRow.Sat, WWord.eval_lin, eval_zero, BitVec.xor_zero] at apart
    rw [eqLin_sat_iff] at ha
    simp only [WWord.eval_lin, eval_xor] at ha
    rcases inv with ⟨zero_, each⟩ | ⟨l, hl, all, each⟩
    · rcases hm with hm | hm
      · refine .inl ⟨by rw [ha, zero_, hm]; rfl, fun j hj => ?_⟩
        rw [getD_snoc len hj]; split
        · exact hm
        · exact each j (by omega)
      · refine .inr ⟨i, by omega, by rw [ha, zero_, hm, BitVec.zero_xor], fun j hj => ?_⟩
        rw [getD_snoc len hj]; split
        · rename_i e; simp [hm, e, ones]
        · rename_i e; rw [each j (by omega)]; simp [e, ones]
    · have hm : m.val w = 0#64 := by
        rcases hm with hm | hm
        · exact hm
        · rw [hm, all, BitVec.and_self] at apart; exact absurd apart (by decide)
      refine .inr ⟨l, by omega, by rw [ha, all, hm, BitVec.xor_zero], fun j hj => ?_⟩
      rw [getD_snoc len hj]; split
      · rename_i e
        have : ¬ j = l := by omega
        simp [hm, this, ones]
      · exact each j (by omega)

/-- The one of `k` things that is chosen. -/
def pickW (zero : WWord) (h : List WWord) (k : Nat) (x : Nat → SlabLin) : SlabM WWord :=
  foldRangeM k zero fun i acc => do
    let a ← allocPrivWord
    emitRow ⟨(h.getD i ⟨0⟩).lin, x i, a.lin.xor acc.lin⟩
    return a

theorem pickW_sound {w : Nat → Word} {zero : WWord} (hz : zero.val w = 0#64) {h : List WWord} {k l : Nat} (hot : Hot w h k l) (x : Nat → SlabLin) :
    SlabSound w (pickW zero h k x) fun r => r.val w = (x l).eval w := by
  unfold pickW
  refine (foldRangeM_sound (w := w) k zero _ (fun i acc => acc.val w = if l < i then (x l).eval w else 0#64) (by simpa using hz) fun i acc hi inv => ?_).weaken
    fun r hr => by rw [hr, ite_eq_left hot.2.1]
  apply (allocPrivWord_sound w).step; intro a _
  apply (emitRow_sound w _).step; intro _ row
  refine SlabSound.pure w a ?_
  simp only [SlabAndRow.Sat, eval_xor, WWord.eval_lin, hot.2.2 i hi, ones_and, BitVec.xor_eq_zero_iff] at row
  have row := congrArg (· ^^^ acc.val w) row
  simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at row
  rw [← row, inv]
  by_cases e : i = l
  · subst e; simp
  · have : l < i + 1 ↔ l < i := by omega
    simp [e, this]

/-! ## The plant's tables -/

/-- The table of a period in which the plant is there. -/
def tableW (avail on start : WWord) (t : Nat) : SlabM WWord :=
  if t = 0 then pure on else do
    let was ← bitMaskW avail (t - 1)
    muxW was on.lin start.lin

/-- The steps of period `t`. -/
def stepsW (avail on start : WWord) (t : Nat) : SlabM WWord := do
  let here ← bitMaskW avail t
  let table ← tableW avail on start t
  muxW here table.lin (SlabLin.const idle)

theorem stepsW_sound {w : Nat → Word} {avail on start : WWord} {v : Plant} (ha : avail.val w = v.avail) (ho : on.val w = v.on)
    (hs : start.val w = v.start) {t : Nat} (ht : t < 64) : SlabSound w (stepsW avail on start t) fun e => e.val w = v.steps t := by
  unfold stepsW
  apply (bitMaskW_sound w avail ht).step; intro here hh
  have table : SlabSound w (tableW avail on start t) fun e => e.val w = if t = 0 ∨ v.avail.getLsbD (t - 1) = true then v.on else v.start := by
    unfold tableW
    by_cases z : t = 0
    · simp only [z, ite_true]
      exact SlabSound.pure w _ (by simp [ho])
    · simp only [z, ite_false, false_or]
      apply (bitMaskW_sound w avail (b := t - 1) (by omega)).step; intro was hw
      refine (muxW_sound w hw _ _).weaken fun d hd => ?_
      rw [hd, WWord.eval_lin, WWord.eval_lin, ha, ho, hs]
  apply table.step; intro e he
  refine (muxW_sound w hh _ _).weaken fun d hd => ?_
  rw [hd, WWord.eval_lin, eval_const, he, ha]; rfl

def costW (zero cost : WWord) (n : Nat) : SlabM WWord :=
  if n = 0 then pure zero else andW (cost.shift (.srl (UInt8.ofNat (16 * (n - 1))))) (SlabLin.const 0xFFFF#64)

/-- What each level costs, and the shift. -/
def costsW (zero shiftC cost : WWord) : SlabM (List WWord) :=
  foldRangeM 5 [] fun n l => do
    let c ← costW zero cost n
    let s ← addNoOverflowW c shiftC
    return l ++ [s]

theorem costsW_sound {w : Nat → Word} {zero shiftC cost : WWord} {v : Plant} (hz : zero.val w = 0#64) (hs : (shiftC.val w).toNat = shift)
    (hc : cost.val w = v.cost) : SlabSound w (costsW zero shiftC cost) fun l => l.length = 5 ∧
      ∀ n < 5, ((l.getD n ⟨0⟩).val w).toNat = v.costOf n + shift := by
  unfold costsW
  refine foldRangeM_sound (w := w) 5 [] _ (fun i (l : List WWord) => l.length = i ∧ ∀ n < i, ((l.getD n ⟨0⟩).val w).toNat = v.costOf n + shift)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ fun n l hn inv => ?_
  have one : SlabSound w (costW zero cost n) fun c => (c.val w).toNat = v.costOf n := by
    unfold costW
    by_cases z : n = 0
    · simp only [z, ite_true]
      exact SlabSound.pure w _ (by simp [hz, Plant.costOf])
    · simp only [z, ite_false]
      refine (andW_sound w _ _).weaken fun c h => ?_
      rw [h, srl_eval cost w (by omega), eval_const, hc, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Plant.costOf, ite_eq_right z]
      exact Nat.and_two_pow_sub_one_eq_mod _ 16
  apply one.step; intro c h
  apply (addNoOverflowW_sound w c shiftC).step; intro s hsum
  refine SlabSound.pure w _ ⟨by simp [inv.1], fun m hm => ?_⟩
  rw [getD_snoc inv.1 hm]; split
  · rename_i e; rw [e, ← hsum, h, hs]
  · exact inv.2 m (by omega)

/-- `0` to `4` times a price. -/
def timesW (zero price : WWord) : SlabM (List WWord) :=
  foldRangeM 4 [zero] fun i l => do
    let s ← addNoOverflowW (l.getD i ⟨0⟩) price
    return l ++ [s]

theorem timesW_sound {w : Nat → Word} {zero price : WWord} (hz : zero.val w = 0#64) : SlabSound w (timesW zero price) fun l => l.length = 5 ∧
    ∀ n < 5, ((l.getD n ⟨0⟩).val w).toNat = n * (price.val w).toNat := by
  unfold timesW
  refine foldRangeM_sound (w := w) 4 [zero] _ (fun i l => l.length = i + 1 ∧ ∀ n < i + 1, ((l.getD n ⟨0⟩).val w).toNat = n * (price.val w).toNat)
    ⟨rfl, fun n h => by obtain rfl : n = 0 := by omega
                        simp [hz]⟩ fun i l _ inv => ?_
  apply (addNoOverflowW_sound w _ price).step; intro s h
  refine SlabSound.pure w _ ⟨by simp [inv.1], fun m hm => ?_⟩
  rw [getD_snoc inv.1 hm]; split
  · rename_i e; rw [← h, inv.2 i (by omega), e, Nat.add_mul, Nat.one_mul]
  · exact inv.2 m (by omega)

/-! ## The bound -/

/-- Entry `x` is no more than `v` when bit `e` of the steps says that the step is one. -/
def underW (steps v x : WWord) (e : Nat) : SlabM Unit := do
  let m ← bitMaskW steps e
  let g ← andW m.lin x.lin
  assertLeW g v

theorem underW_sound (w : Nat → Word) (steps v x : WWord) {e : Nat} (he : e < 64) : SlabSound w (underW steps v x e) fun _ =>
    (steps.val w).getLsbD e = true → (x.val w).toNat ≤ (v.val w).toNat := by
  unfold underW
  apply (bitMaskW_sound w steps he).step; intro m hm
  apply (andW_sound w _ _).step; intro g hg
  refine (assertLeW_sound w g v).weaken fun _ le on => ?_
  rw [hg, WWord.eval_lin, WWord.eval_lin, hm, on, ones_and] at le
  exact le

/-- What a period at level `n` costs, with the bound after it. -/
def afterW (T : Nat) (costs : List WWord) (dp : WVec (5 * T)) (t n : Nat) : SlabM WWord :=
  if t + 1 < T then addNoOverflowW (costs.getD n ⟨0⟩) (nth dp (5 * (t + 1) + n)) else pure (costs.getD n ⟨0⟩)

/-- The inequalities of the steps to level `n` in period `t`. -/
def bellW (T : Nat) (steps : WWord) (times costs : List WWord) (dp : WVec (5 * T)) (t n : Nat) : SlabM Unit := do
  let v ← allocPrivWord
  let l ← addNoOverflowW v (times.getD n ⟨0⟩)
  let r ← afterW T costs dp t n
  assertEqW l r
  foldRangeM 5 () fun p _ => underW steps v (nth dp (5 * t + p)) (5 * p + n)

/-- `Bellman`, in period `t`. -/
def BellAt (T : Nat) (v : Plant) (price dp : Nat → Nat → Nat) (t : Nat) : Prop :=
  ∀ p < 5, ∀ n < 5, StepOk v t p n → dp t p + n * price t v.bus ≤ v.costOf n + shift + if t + 1 < T then dp (t + 1) n else 0

theorem bellW_sound {w : Nat → Word} {T : Nat} {steps : WWord} {times costs : List WWord} {dp : WVec (5 * T)} {t n : Nat} (hn : n < 5) {v : Plant} {price : Nat}
    (hs : steps.val w = v.steps t) (ht : ((times.getD n ⟨0⟩).val w).toNat = n * price) (hc : ((costs.getD n ⟨0⟩).val w).toNat = v.costOf n + shift) :
    SlabSound w (bellW T steps times costs dp t n) fun _ => ∀ p < 5, StepOk v t p n →
      ((nth dp (5 * t + p)).val w).toNat + n * price ≤ v.costOf n + shift + if t + 1 < T then ((nth dp (5 * (t + 1) + n)).val w).toNat else 0 := by
  unfold bellW
  apply (allocPrivWord_sound w).step; intro x _
  apply (addNoOverflowW_sound w _ _).step; intro l hl
  have right : SlabSound w (afterW T costs dp t n) fun r => (r.val w).toNat = v.costOf n + shift +
      if t + 1 < T then ((nth dp (5 * (t + 1) + n)).val w).toNat else 0 := by
    unfold afterW
    by_cases e : t + 1 < T
    · simp only [e, ite_true]
      exact (addNoOverflowW_sound w _ _).weaken fun r h => by rw [← h, hc]
    · simp only [e, ite_false]
      exact SlabSound.pure w _ (by rw [hc]; rfl)
  apply right.step; intro r hr
  apply (assertEqW_sound w l r).step; intro _ same
  refine (foldRangeM_sound (w := w) 5 () _ (fun i _ => ∀ p < i, StepOk v t p n → ((nth dp (5 * t + p)).val w).toNat ≤ (x.val w).toNat)
    (fun _ h => absurd h (Nat.not_lt_zero _)) fun p _ hp inv => ?_).weaken fun _ all p hp ok => ?_
  · refine (underW_sound w steps x (nth dp (5 * t + p)) (e := 5 * p + n) (by omega)).weaken fun _ h q hq ok => ?_
    by_cases e : q = p
    · subst e; exact h (by rw [hs]; exact ok)
    · exact inv q (by omega) ok
  · have := all p hp ok
    rw [← hr, ← same, ← hl, ht]; omega

/-! ## A period -/

/-- Where the plan is: its level, as a choice; what it was paid and what it cost, with the shifts; and its words. -/
structure Going where
  level : List WWord
  paid : WWord
  spent : WWord
  words : List WWord

/-- What a plan puts into the buses from `5 g` on: `q` in its own. -/
def laneW (zero : WWord) (bus : List WWord) (B : Nat) (q : WWord) (g : Nat) : SlabM WWord :=
  pickW zero bus B fun b => if b / 5 = g then q.shift (.sll (UInt8.ofNat (12 * (b % 5)))) else SlabLin.zero

def periodW (S : Shape) (zero : WWord) (bus : List WWord) (price : WVec (S.T * S.B)) (avail on start : WWord) (costs : List WWord) (dp : WVec (5 * S.T)) (t : Nat)
    (st : Going) : SlabM Going := do
  let e ← stepsW avail on start t
  let p ← pickW zero bus S.B fun b => (nth price (t * S.B + b)).lin
  let times ← timesW zero p
  foldRangeM 5 () fun n _ => bellW S.T e times costs dp t n
  let h ← oneHotW zero 5
  let row ← pickW zero st.level 5 fun p => e.shift (.srl (UInt8.ofNat (5 * p)))
  let ok ← pickW zero h 5 fun n => row.shift (.srl (UInt8.ofNat n))
  emitRow ⟨ok.lin, SlabLin.const 1#64, SlabLin.const 1#64⟩
  let c ← pickW zero h 5 fun n => (costs.getD n ⟨0⟩).lin
  let spent ← addNoOverflowW st.spent c
  let m ← pickW zero h 5 fun n => (times.getD n ⟨0⟩).lin
  let paid ← addNoOverflowW st.paid m
  let q ← pickW zero h 5 fun n => SlabLin.const (BitVec.ofNat 64 n)
  let words ← foldRangeM S.groups st.words fun g l => do
    let x ← laneW zero bus S.B q g
    return l ++ [x]
  return ⟨h, paid, spent, words⟩

/-- After `t` periods. -/
def GoneBy (w : Nat → Word) (S : Shape) (v : Plant) (price dp : Nat → Nat → Nat) (t : Nat) (st : Going) : Prop :=
  ∃ q : Nat → Nat, (∀ s < t, q s < 5 ∧ StepOk v s (before v q s) (q s)) ∧ Hot w st.level 5 (before v q t) ∧
    ((st.paid.val w).toNat : Int) = sumGoods t (fun s => (q s : Int) * price s v.bus) ∧
    ((st.spent.val w).toNat : Int) = sumGoods t (fun s => (v.costOf (q s) : Int)) + t * shift ∧
    st.words.length = t * S.groups ∧ (∀ s < t, ∀ g < S.groups, ((st.words.getD (s * S.groups + g) ⟨0⟩).val w).toNat = lane v q s g) ∧
    ∀ s < t, BellAt S.T v price dp s

theorem periodW_sound {w : Nat → Word} {S : Shape} {zero : WWord} {bus : List WWord} {price : WVec (S.T * S.B)} {avail on start : WWord} {costs : List WWord}
    {dp : WVec (5 * S.T)} {v : Plant} (hz : zero.val w = 0#64) (hb : Hot w bus S.B v.bus) (ha : avail.val w = v.avail) (ho : on.val w = v.on)
    (hs : start.val w = v.start) (hc : ∀ n < 5, ((costs.getD n ⟨0⟩).val w).toNat = v.costOf n + shift) {t : Nat} (ht : t < 64) {st : Going}
    (inv : GoneBy w S v (fun t b => ((nth price (t * S.B + b)).val w).toNat) (fun t p => ((nth dp (5 * t + p)).val w).toNat) t st) :
    SlabSound w (periodW S zero bus price avail on start costs dp t st)
      (GoneBy w S v (fun t b => ((nth price (t * S.B + b)).val w).toNat) (fun t p => ((nth dp (5 * t + p)).val w).toNat) (t + 1)) := by
  obtain ⟨q, runs, hot, paid_, spent_, len, lanes, bells⟩ := inv
  unfold periodW
  apply (stepsW_sound (v := v) ha ho hs ht).step; intro e he
  apply (pickW_sound hz hb _).step; intro p hp
  rw [WWord.eval_lin] at hp
  apply (timesW_sound hz).step; intro times htimes
  have bell : SlabSound w (foldRangeM 5 () fun n _ => bellW S.T e times costs dp t n) fun _ =>
      BellAt S.T v (fun t b => ((nth price (t * S.B + b)).val w).toNat) (fun t p => ((nth dp (5 * t + p)).val w).toNat) t := by
    refine (foldRangeM_sound (w := w) 5 () _ (fun i _ => ∀ n < i, ∀ p < 5, StepOk v t p n → ((nth dp (5 * t + p)).val w).toNat +
      n * ((nth price (t * S.B + v.bus)).val w).toNat ≤ v.costOf n + shift + if t + 1 < S.T then ((nth dp (5 * (t + 1) + n)).val w).toNat else 0)
      (fun _ h => absurd h (Nat.not_lt_zero _)) fun n _ hn inv => ?_).weaken fun _ all p hp n hn ok => all n hn p hp ok
    refine (bellW_sound (dp := dp) (price := ((nth price (t * S.B + v.bus)).val w).toNat) hn he (by rw [htimes.2 n hn, hp]) (hc n hn)).weaken fun _ h m hm => ?_
    by_cases c : m = n
    · subst c; exact h
    · exact inv m (by omega)
  apply bell.step; intro _ bellNow
  apply (oneHotW_sound hz 5).step; intro h ⟨l, hl⟩
  have prev5 : before v q t < 5 := hot.2.1
  have l5 : l < 5 := hl.2.1
  apply (pickW_sound hz hot _).step; intro row hrow
  rw [srl_eval e w (by omega), he] at hrow
  apply (pickW_sound hz hl _).step; intro ok hok
  rw [srl_eval row w (by omega), hrow] at hok
  apply (emitRow_sound w _).step; intro _ legal
  apply (pickW_sound hz hl _).step; intro c hcost
  rw [WWord.eval_lin] at hcost
  apply (addNoOverflowW_sound w _ _).step; intro spent hspent
  apply (pickW_sound hz hl _).step; intro m hm
  rw [WWord.eval_lin] at hm
  apply (addNoOverflowW_sound w _ _).step; intro paid hpaid
  apply (pickW_sound hz hl _).step; intro x hx
  rw [eval_const] at hx
  have words : SlabSound w (foldRangeM S.groups st.words fun g l => do let y ← laneW zero bus S.B x g; return l ++ [y]) fun ws =>
      ws.length = t * S.groups + S.groups ∧ (∀ k < t * S.groups, ws.getD k ⟨0⟩ = st.words.getD k ⟨0⟩) ∧
        ∀ g < S.groups, ((ws.getD (t * S.groups + g) ⟨0⟩).val w).toNat = if v.bus / 5 = g then l * 4096 ^ (v.bus % 5) else 0 := by
    refine foldRangeM_sound (w := w) S.groups st.words _ (fun i ws => ws.length = t * S.groups + i ∧ (∀ k < t * S.groups, ws.getD k ⟨0⟩ = st.words.getD k ⟨0⟩) ∧
      ∀ g < i, ((ws.getD (t * S.groups + g) ⟨0⟩).val w).toNat = if v.bus / 5 = g then l * 4096 ^ (v.bus % 5) else 0)
      ⟨len, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ fun g ws hg inv => ?_
    unfold laneW
    apply (pickW_sound hz hb _).step; intro y hy
    refine SlabSound.pure w _ ⟨by simp [inv.1, Nat.add_assoc], fun k hk => ?_, fun g' hg' => ?_⟩
    · rw [getD_snoc inv.1 (by omega), ite_eq_right (by omega), inv.2.1 k hk]
    · rw [getD_snoc inv.1 (by omega)]
      by_cases e : g' = g
      · subst e
        rw [ite_eq_left rfl, hy]
        by_cases f : v.bus / 5 = g'
        · rw [ite_eq_left f, ite_eq_left f, sll_eval x w (by omega), hx, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
            Nat.mod_eq_of_lt (show l < 2 ^ 64 by omega), show 2 ^ (12 * (v.bus % 5)) = 4096 ^ (v.bus % 5) by rw [Nat.pow_mul]]
          refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul (show l ≤ 4 by omega) (Nat.pow_le_pow_right (by decide) (show v.bus % 5 ≤ 4 by omega))) (by decide))
        · rw [ite_eq_right f, ite_eq_right f, eval_zero]; rfl
      · rw [ite_eq_right (by omega), inv.2.2 g' (by omega)]
  apply words.step; intro ws ⟨wlen, old, new⟩
  refine SlabSound.pure w _ ?_
  let q' : Nat → Nat := fun s => if s = t then l else q s
  have qs : ∀ s < t, q' s = q s := fun s hs => ite_eq_right (by omega)
  have qt : q' t = l := ite_eq_left rfl
  have bs : ∀ s ≤ t, before v q' s = before v q s := fun s hs => by
    unfold before; split
    · rfl
    · exact qs _ (by omega)
  refine ⟨q', fun s hs => ?_, ?_, ?_, ?_, ?_, fun s hs g hg => ?_, fun s hs => ?_⟩
  · by_cases c : s = t
    · subst c
      rw [qt, bs s (Nat.le_refl _)]
      refine ⟨l5, ?_⟩
      simp only [SlabAndRow.Sat, WWord.eval_lin, eval_const, hok] at legal
      have bit := congrArg (fun z : Word => z.getLsbD 0) legal
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, Nat.add_zero, BitVec.getLsbD_zero] at bit
      have one : (1#64 : Word).getLsbD 0 = true := by decide
      rw [one, Bool.and_true, Bool.xor_true, Bool.not_eq_eq_eq_not, Bool.not_false] at bit
      exact bit
    · rw [qs s (by omega), bs s (by omega)]; exact runs s (by omega)
  · have : before v q' (t + 1) = l := by simp [before, qt]
    rw [this]; exact hl
  · show ((paid.val w).toNat : Int) = _
    rw [← hpaid, hm, htimes.2 l l5, hp, Int.natCast_add, paid_]
    have old : sumGoods t (fun s => (q' s : Int) * ((nth price (s * S.B + v.bus)).val w).toNat) =
        sumGoods t fun s => (q s : Int) * ((nth price (s * S.B + v.bus)).val w).toNat := sumGoods_congr fun s hs => by rw [qs s hs]
    simp only [sumGoods, qt, Int.natCast_mul]
    rw [old]
  · show ((spent.val w).toNat : Int) = _
    rw [← hspent, hcost, hc l l5, Int.natCast_add, spent_]
    have old : sumGoods t (fun s => (v.costOf (q' s) : Int)) = sumGoods t fun s => (v.costOf (q s) : Int) := sumGoods_congr fun s hs => by rw [qs s hs]
    simp only [sumGoods, qt, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    rw [old]
    omega
  · show ws.length = _
    rw [wlen, Nat.add_mul, Nat.one_mul]
  · show ((ws.getD (s * S.groups + g) ⟨0⟩).val w).toNat = _
    by_cases c : s = t
    · subst c; rw [new g hg]; simp only [lane, qt]
    · have low : s * S.groups + g < t * S.groups := by
        have : (s + 1) * S.groups ≤ t * S.groups := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      rw [old _ low, lanes s (by omega) g hg]; simp only [lane, qs s (by omega)]
  · by_cases c : s = t
    · subst c; exact bellNow
    · exact bells s (by omega)

/-! ## A provider's circuit -/

/-- `"DWPLANT1"`, `"DWPIECE1"`. -/
def plantPfx : List UInt8 := [0x44, 0x57, 0x50, 0x4C, 0x41, 0x4E, 0x54, 0x31]
def piecePfx : List UInt8 := [0x44, 0x57, 0x50, 0x49, 0x45, 0x43, 0x45, 0x31]

/-- Values that one seal has. -/
def perSeal : Nat := 11

/-- Values of a provider: a word for each period and five buses, and how far it is from its bound. -/
def Shape.values (S : Shape) : Nat := S.T * S.groups + 1
/-- Seals of a piece. -/
def Shape.seals (S : Shape) : Nat := (S.values + 10) / 11

theorem Shape.values_fit (S : Shape) : S.values ≤ 11 * S.seals := by unfold Shape.seals; omega

/-- The digest of a plant, for its epoch and its place. -/
def plantSeal (head : List Word) (v : Plant) (salt : List Word) : List Word :=
  turboShake256Block50 (plantPfx ++ (head ++ [BitVec.ofNat 64 v.bus, BitVec.ofNat 64 v.init, v.on, v.start, v.avail, v.cost] ++ salt).flatMap le8) 0x1A

/-- Seal `c` of a piece `r`. -/
def pieceSeal (r : Nat → Word) (c : Nat) (salt : List Word) : List Word :=
  turboShake256Block50 (piecePfx ++ (((List.range 11).map fun j => r (11 * c + j)) ++ salt).flatMap le8) 0x1A

/-- Seven words of a list of digests, from the one numbered `d` on. -/
def digestAt (l : List Word) (d : Nat) : List Word := (List.range 7).map fun j => l.getD (7 * d + j) 0#64

/-- A provider's values. What is over its last one is zero. -/
def valueOf (S : Shape) (v : Plant) (q : Nat → Nat) (over k : Nat) : Word :=
  if k < S.T * S.groups then BitVec.ofNat 64 (lane v q (k / S.groups) (k % S.groups)) else if k = S.T * S.groups then BitVec.ofNat 64 over else 0#64

structure PlanPub (S : Shape) (P : Nat) where
  head : WVec 3
  price : WVec (S.T * S.B)
  plant : WVec 7
  asset : WVec 4
  cm : WVec 4
  pieces : WVec (7 * (P * S.seals))

def PlanPub.indices {S : Shape} {P : Nat} (p : PlanPub S P) : List Nat :=
  p.head.indices ++ (p.price.indices ++ (p.plant.indices ++ (p.asset.indices ++ (p.cm.indices ++ p.pieces.indices))))

def allocPlanPub (S : Shape) (P : Nat) : SlabM (PlanPub S P) := do
  let head ← allocPubVec 3
  let price ← allocPubVec (S.T * S.B)
  let plant ← allocPubVec 7
  let asset ← allocPubVec 4
  let cm ← allocPubVec 4
  let pieces ← allocPubVec (7 * (P * S.seals))
  return ⟨head, price, plant, asset, cm, pieces⟩

def numberW (k : Nat) : SlabLin := SlabLin.const (BitVec.ofNat 64 k)

/-- Seal `c` of piece `a`, of the words `r`, which have the pieces one after the other. -/
def sealPieceW {n m : Nat} (width seals : Nat) (r : WVec n) (digests : WVec m) (a c : Nat) : SlabM Unit := do
  let salt ← allocPrivVec 4
  let d ← seal50W piecePfx (slice r (a * width + 11 * c) 11 ++w salt) 0x1A
  assertEqVec d (slice digests (7 * (a * seals + c)) 7)

/-- The pieces of value `k` add up to `x`. -/
def addUpW {n : Nat} (zero : WWord) (width P : Nat) (r : WVec n) (x : WWord) (k : Nat) : SlabM Unit := do
  let s ← foldRangeM P zero fun a acc => addModW acc (nth r (a * width + k))
  assertEqW s x

def planBody (S : Shape) (P : Nat) (p : PlanPub S P) : SlabM Unit := do
  let zero ← allocPrivWord
  assertEqConstW zero 0#64
  let shiftC ← allocPrivWord
  assertEqConstW shiftC (BitVec.ofNat 64 shift)
  -- The plant.
  let hb ← oneHotW zero S.B
  let bus ← pickW zero hb S.B numberW
  let hi ← oneHotW zero 5
  let init ← pickW zero hi 5 numberW
  let on ← allocPrivWord
  let start ← allocPrivWord
  let avail ← allocPrivWord
  let cost ← allocPrivWord
  let salt ← allocPrivVec 4
  let d ← seal50W plantPfx ((p.head ++w WVec.cons bus (WVec.cons init (WVec.cons on (WVec.cons start (WVec.cons avail (WVec.ofSingle cost)))))) ++w salt) 0x1A
  assertEqVec d p.plant
  -- Its bound, its plan, and what is between them.
  let costs ← costsW zero shiftC cost
  let dp ← allocPrivVec (5 * S.T)
  let st ← foldRangeM S.T ⟨hi, zero, zero, []⟩ (periodW S zero hb p.price avail on start costs dp)
  let low ← pickW zero hi 5 fun l => (nth dp l).lin
  let over ← allocPrivWord
  let x ← addNoOverflowW low st.paid
  let y ← addNoOverflowW x over
  assertEqW y st.spent
  -- Its note.
  let owner ← allocPrivVec 4
  let tag ← allocPrivVec 4
  assertZeroVec tag
  let nsalt ← allocPrivVec 3
  let cm ← turboShake1BlockW note5Tag (p.asset ++w (WVec.ofSingle st.paid ++w (owner ++w (tag ++w nsalt)))) poolDomain
  assertEqVec cm p.cm
  -- Its pieces.
  let r ← allocPrivVec (P * (11 * S.seals))
  foldRangeM P () fun a _ => foldRangeM S.seals () fun c _ => sealPieceW (11 * S.seals) S.seals r p.pieces a c
  foldRangeM (11 * S.seals) () fun k _ =>
    addUpW zero (11 * S.seals) P r (if k < S.T * S.groups then st.words.getD k ⟨0⟩ else if k = S.T * S.groups then over else zero) k

def planM (S : Shape) (P : Nat) : SlabM (PlanPub S P) := do
  let p ← allocPlanPub S P
  planBody S P p
  return p

/-- What a provider proves. -/
def planCircuit (S : Shape) (P : Nat) : SlabCircuit := circuitOf (planM S P) PlanPub.indices

/-- The prices that a list of words says. -/
def priceOf (S : Shape) (price : List Word) (t b : Nat) : Nat := (price.getD (t * S.B + b) 0#64).toNat

/-- **What a provider's proof has.** -/
structure Plan (S : Shape) (P : Nat) (head price plant asset cm pieces : List Word) where
  v : Plant
  q : Nat → Nat
  low : Nat
  over : Nat
  part : Part S (priceOf S price) v q low over
  /-- It could not be further than a word says. -/
  small : over ≤ S.T * 2 ^ 18
  salt : List Word
  sealed : plant = plantSeal head v salt
  owner : List Word
  nsalt : List Word
  amount : Word
  worth : (amount.toNat : Int) = credit S v (priceOf S price) q
  note : cm = note5Commit asset amount owner (List.replicate 4 0#64) nsalt
  /-- Value `k` of piece `a`. -/
  r : Nat → Nat → Word
  salts : Nat → Nat → List Word
  seals : ∀ a < P, ∀ c < S.seals, digestAt pieces (a * S.seals + c) = pieceSeal (r a) c (salts a c)
  adds : ∀ k < 11 * S.seals, sumW P (fun a => r a k) = valueOf S v q over k

theorem slice_digest {m : Nat} (digests : WVec m) (w : Nat → Word) {d : Nat} (h : 7 * d + 7 ≤ m) :
    (slice digests (7 * d) 7).vals w = digestAt (digests.vals w) d := by
  rw [slice_vals]
  exact List.map_congr_left fun j hj => nth_val _ _ (by have := List.mem_range.1 hj; omega)

theorem sealPieceW_sound (w : Nat → Word) {n m : Nat} (width seals : Nat) (r : WVec n) (digests : WVec m) (a c : Nat) (fits : 7 * (a * seals + c) + 7 ≤ m) :
    SlabSound w (sealPieceW width seals r digests a c) fun _ =>
      ∃ salt, digestAt (digests.vals w) (a * seals + c) = pieceSeal (fun k => (nth r (a * width + k)).val w) c salt := by
  unfold sealPieceW
  apply (allocPrivVec_sound w 4).step; intro salt _
  apply (seal50W_sound w _ _ _).step; intro d hd
  refine (assertEqVec_sound w _ _).weaken fun _ h => ⟨salt.vals w, ?_⟩
  rw [← slice_digest digests w fits, ← h, hd, WVec.vals_append, slice_vals]
  simp only [pieceSeal, Nat.add_assoc]

theorem addUpW_sound {w : Nat → Word} {n : Nat} {zero : WWord} (hz : zero.val w = 0#64) (width P : Nat) (r : WVec n) (x : WWord) (k : Nat) :
    SlabSound w (addUpW zero width P r x k) fun _ => sumW P (fun a => (nth r (a * width + k)).val w) = x.val w := by
  unfold addUpW
  apply (foldRangeM_sound (w := w) P zero _ (fun i acc => acc.val w = sumW i fun a => (nth r (a * width + k)).val w) hz fun a acc _ inv =>
    (addModW_sound w _ _).weaken fun s h => by rw [h, inv]; rfl).step
  intro s hs
  exact (assertEqW_sound w s x).weaken fun _ h => by rw [← hs, h]

theorem planBody_sound (w : Nat → Word) {S : Shape} (some_ : 0 < S.T) (short : S.T ≤ 64) (P : Nat) (p : PlanPub S P) : SlabSound w (planBody S P p) fun _ =>
    Nonempty (Plan S P (p.head.vals w) (p.price.vals w) (p.plant.vals w) (p.asset.vals w) (p.cm.vals w) (p.pieces.vals w)) := by
  unfold planBody
  apply (allocPrivWord_sound w).step; intro zero _
  apply (assertEqConstW_sound w _ _).step; intro _ hz
  apply (allocPrivWord_sound w).step; intro shiftC _
  apply (assertEqConstW_sound w _ _).step; intro _ hshift
  apply (oneHotW_sound hz S.B).step; intro hb ⟨bus_, hotB⟩
  apply (pickW_sound hz hotB _).step; intro bus hbus
  apply (oneHotW_sound hz 5).step; intro hi ⟨init_, hotI⟩
  apply (pickW_sound hz hotI _).step; intro init hinit
  apply (allocPrivWord_sound w).step; intro on _
  apply (allocPrivWord_sound w).step; intro start _
  apply (allocPrivWord_sound w).step; intro avail _
  apply (allocPrivWord_sound w).step; intro cost _
  apply (allocPrivVec_sound w 4).step; intro salt _
  apply (seal50W_sound w _ _ _).step; intro d hd
  apply (assertEqVec_sound w _ _).step; intro _ sealed
  let v : Plant := ⟨bus_, init_, on.val w, start.val w, avail.val w, cost.val w⟩
  apply (costsW_sound (v := v) hz (by rw [hshift]; decide) rfl).step; intro costs ⟨_, hcosts⟩
  apply (allocPrivVec_sound w (5 * S.T)).step; intro dp _
  let price : Nat → Nat → Nat := fun t b => ((nth p.price (t * S.B + b)).val w).toNat
  let dpf : Nat → Nat → Nat := fun t l => ((nth dp (5 * t + l)).val w).toNat
  apply (foldRangeM_sound (w := w) S.T ⟨hi, zero, zero, []⟩ (periodW S zero hb p.price avail on start costs dp) (GoneBy w S v price dpf)
    ⟨fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _), hotI, by rw [hz]; rfl, by rw [hz]; simp [sumGoods], by simp, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
    fun t st ht inv => periodW_sound (v := v) hz hotB rfl rfl rfl hcosts (by omega) inv).step
  intro st ⟨q, runs, _, paid, spent, _, lanes, bells⟩
  apply (pickW_sound hz hotI _).step; intro low hlow
  rw [WWord.eval_lin] at hlow
  apply (allocPrivWord_sound w).step; intro over _
  apply (addNoOverflowW_sound w _ _).step; intro x hx
  apply (addNoOverflowW_sound w _ _).step; intro y hy
  apply (assertEqW_sound w _ _).step; intro _ balance
  apply (allocPrivVec_sound w 4).step; intro owner _
  apply (allocPrivVec_sound w 4).step; intro tag _
  apply (assertZeroVec_sound w tag).step; intro _ htag
  apply (allocPrivVec_sound w 3).step; intro nsalt _
  apply (turboShake1BlockW_sound w _ _ _).step; intro cm hcm
  apply (assertEqVec_sound w _ _).step; intro _ hnote
  apply (allocPrivVec_sound w (P * (11 * S.seals))).step; intro r _
  let W := 11 * S.seals
  have seals : SlabSound w (foldRangeM P () fun a _ => foldRangeM S.seals () fun c _ => sealPieceW W S.seals r p.pieces a c) fun _ =>
      ∀ a < P, ∀ c < S.seals, ∃ s, digestAt (p.pieces.vals w) (a * S.seals + c) = pieceSeal (fun k => (nth r (a * W + k)).val w) c s := by
    refine foldRangeM_sound (w := w) P () _ (fun i _ => ∀ a < i, ∀ c < S.seals, ∃ s, digestAt (p.pieces.vals w) (a * S.seals + c) =
      pieceSeal (fun k => (nth r (a * W + k)).val w) c s) (fun _ h => absurd h (Nat.not_lt_zero _)) fun a _ ha inv => ?_
    refine (foldRangeM_sound (w := w) S.seals () _ (fun i _ => ∀ c < i, ∃ s, digestAt (p.pieces.vals w) (a * S.seals + c) =
      pieceSeal (fun k => (nth r (a * W + k)).val w) c s) (fun _ h => absurd h (Nat.not_lt_zero _)) fun c _ hc inner => ?_).weaken fun _ h b hb => ?_
    · refine (sealPieceW_sound w W S.seals r p.pieces a c ?_).weaken fun _ h c' hc' => ?_
      · have : (a + 1) * S.seals ≤ P * S.seals := Nat.mul_le_mul_right _ ha
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · by_cases e : c' = c
        · subst e; exact h
        · exact inner c' (by omega)
    · by_cases e : b = a
      · subst e; exact h
      · exact inv b (by omega)
  apply seals.step; intro _ hseals
  have fold := foldRangeM_sound (w := w) W () (fun k _ => addUpW zero W P r (if k < S.T * S.groups then st.words.getD k ⟨0⟩ else if k = S.T * S.groups then over else zero) k)
    (fun i _ => ∀ k < i, sumW P (fun a => (nth r (a * W + k)).val w) =
      (if k < S.T * S.groups then st.words.getD k ⟨0⟩ else if k = S.T * S.groups then over else zero : WWord).val w)
    (fun _ h => absurd h (Nat.not_lt_zero _)) fun k _ _ inv => (addUpW_sound hz W P r _ k).weaken fun _ h j hj => by
      by_cases e : j = k
      · subst e; exact h
      · exact inv j (by omega)
  refine fold.weaken fun _ adds => ?_
  -- What it comes to.
  have prices : ∀ t < S.T, price t v.bus = priceOf S (p.price.vals w) t v.bus := fun t ht => by
    have : t * S.B + bus_ < S.T * S.B := by
      have : (t + 1) * S.B ≤ S.T * S.B := Nat.mul_le_mul_right _ ht
      have := hotB.2.1
      rw [Nat.add_mul, Nat.one_mul] at *; omega
    simp only [price, priceOf, v]
    rw [nth_val _ _ this]
  have pays : ((st.paid.val w).toNat : Int) = credit S v (priceOf S (p.price.vals w)) q := by
    rw [paid]; exact sumGoods_congr fun t ht => by rw [prices t ht]
  have legal : Legal S v q := runs
  have bell : Bellman S v (priceOf S (p.price.vals w)) dpf := fun t ht l hl n hn ok => by
    have := bells t ht l hl n hn ok
    rwa [prices t ht] at this
  have lowEq : dpf 0 v.init = (low.val w).toNat := by
    rw [hlow]; simp only [dpf, v, Nat.mul_zero, Nat.zero_add]
  have far : regret S v (priceOf S (p.price.vals w)) (low.val w).toNat q = ((over.val w).toNat : Int) := by
    have e : (st.spent.val w).toNat = (low.val w).toNat + (st.paid.val w).toNat + (over.val w).toNat := by rw [← balance, ← hy, ← hx]
    simp only [regret, planCost]
    rw [← pays]
    omega
  have bounded : (over.val w).toNat ≤ S.T * 2 ^ 18 := by
    have e : (st.spent.val w).toNat = (low.val w).toNat + (st.paid.val w).toNat + (over.val w).toNat := by rw [← balance, ← hy, ← hx]
    have c := sum_le_const (n := S.T) (f := fun s => (v.costOf (q s) : Int)) (c := 2 ^ 16) fun s _ => by have := v.costOf_lt (q s); omega
    have s17 : shift = 2 ^ 17 := rfl
    rw [s17] at spent
    omega
  refine ⟨{
    v := v, q := q, low := (low.val w).toNat, over := (over.val w).toNat
    part := ⟨hotB.2.1, legal, fun r hr => by rw [← lowEq]; exact bound_of_bellman some_ hotI.2.1 bell hr, far⟩
    small := bounded
    salt := salt.vals w
    sealed := ?_
    owner := owner.vals w, nsalt := nsalt.vals w, amount := st.paid.val w, worth := pays
    note := ?_
    r := fun a k => (nth r (a * W + k)).val w
    salts := fun a c => if h : a < P ∧ c < S.seals then Classical.choose (hseals a h.1 c h.2) else []
    seals := fun a ha c hc => ?_
    adds := fun k hk => ?_ }⟩
  · rw [← sealed, hd]
    simp only [WVec.vals_append, WVec.vals_cons, WVec.vals_ofSingle, plantSeal, hbus, hinit, numberW, eval_const, v]
  · rw [← hnote, hcm]
    simp only [WVec.vals_append, WVec.vals_ofSingle, htag]
    simp only [note5Commit, note5Words, List.append_assoc]
    rfl
  · rw [dite_eq_left ⟨ha, hc⟩]
    exact Classical.choose_spec (hseals a ha c hc)
  · rw [adds k hk]
    unfold valueOf
    by_cases h₁ : k < S.T * S.groups
    · rw [ite_eq_left h₁, ite_eq_left h₁]
      have pos : 0 < S.groups := Nat.pos_of_ne_zero fun z => by rw [z] at h₁; omega
      have hk' : k / S.groups * S.groups + k % S.groups = k := Nat.div_add_mod' k S.groups
      have l := lanes (k / S.groups) ((Nat.div_lt_iff_lt_mul pos).2 h₁) (k % S.groups) (Nat.mod_lt _ pos)
      rw [hk'] at l
      apply BitVec.eq_of_toNat_eq
      rw [l, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (by rw [← l]; exact BitVec.isLt _)).symm
    · rw [ite_eq_right h₁, ite_eq_right h₁]
      by_cases h₂ : k = S.T * S.groups
      · rw [ite_eq_left h₂, ite_eq_left h₂]; simp
      · rw [ite_eq_right h₂, ite_eq_right h₂, hz]

/-- **A satisfying trace is a plan.** Nothing is assumed of the hash. -/
theorem planCircuit_sound {S : Shape} (some_ : 0 < S.T) (short : S.T ≤ 64) {P : Nat} {head price plant asset cm pieces : List Word} (h₁ : head.length = 3)
    (h₂ : price.length = S.T * S.B) (h₃ : plant.length = 7) (h₄ : asset.length = 4) (h₅ : cm.length = 4) {w : Nat → Word}
    (sat : (planCircuit S P).Sat (head ++ (price ++ (plant ++ (asset ++ (cm ++ pieces))))) w) : Nonempty (Plan S P head price plant asset cm pieces) := by
  have sound : SlabSound w (planM S P) fun p =>
      Nonempty (Plan S P (p.head.vals w) (p.price.vals w) (p.plant.vals w) (p.asset.vals w) (p.cm.vals w) (p.pieces.vals w)) := by
    unfold planM
    apply (show SlabSound w (allocPlanPub S P) fun _ => True from ⟨fun _ _ => trivial⟩).step
    intro p _
    apply (planBody_sound w some_ short P p).step
    intro _ h
    exact SlabSound.pure w p h
  obtain ⟨io, ok⟩ := circuitOf_sound sound sat
  generalize ((planM S P).run SlabSt.empty).1 = p at io ok
  simp only [PlanPub.indices, List.map_append, WVec.map_indices] at io
  obtain ⟨e₁, io⟩ := List.append_inj io (by simp [h₁])
  obtain ⟨e₂, io⟩ := List.append_inj io (by simp [h₂])
  obtain ⟨e₃, io⟩ := List.append_inj io (by simp [h₃])
  obtain ⟨e₄, io⟩ := List.append_inj io (by simp [h₄])
  obtain ⟨e₅, e₆⟩ := List.append_inj io (by simp [h₅])
  rw [e₁, e₂, e₃, e₄, e₅, e₆]; exact ok

/-! ## A custodian's circuit -/

structure SumPub (C : Nat) where
  /-- All bits where there is a provider. -/
  used : WWord
  digests : WVec (7 * C)

/-- Its words, after those of the sum before it. -/
def sumStart (C : Nat) : SlabSt := { SlabSt.empty with nextWord := 11 * C }

def allocSumPub (C : Nat) : SlabM (SumPub C) := do
  let used ← allocPubWord
  let digests ← allocPubVec (7 * C)
  return ⟨used, digests⟩

def sumWords (C : Nat) : SumPub C := ((allocSumPub C).run (sumStart C)).1

/-- One provider: its piece, and the sum with it. The sum before it is in the words from `0` on, and the one after in those from `next` on. -/
def sumBody (C next : Nat) (p : SumPub C) : SlabM Unit := do
  assertBoolW p.used
  let r ← allocPrivVec (11 * C)
  assertZeroWhenMaskZeroVec p.used r
  foldRangeM C () fun c _ => do
    let salt ← allocPrivVec 4
    let d ← seal50W piecePfx (slice r (11 * c) 11 ++w salt) 0x1A
    assertGatedEqVec p.used (slice p.digests (7 * c) 7) d
  foldRangeM (11 * C) () fun k _ => do
    let s ← addModW ⟨k⟩ (nth r k)
    assertEqW s ⟨next + k⟩

def sumRun (C next : Nat) : SlabSt := ((sumBody C next (sumWords C)).run ((allocSumPub C).run (sumStart C)).2).2

/-- Words of a provider. -/
def stride (C : Nat) : Nat := (sumRun C 0).nextWord

def sumBlock (C m : Nat) : UniformRowBlock where
  count := m
  idxBase := 0
  refs := (List.range (stride C + 11 * C)).map fun k => .affine k (stride C)
  templateAndRows := (sumRun C (stride C)).rowsRev.reverse

/-- What a custodian proves of one piece, of up to `m` providers. -/
def sumCircuit (C m : Nat) : SlabCircuit where
  numWords := m * stride C + 11 * C
  pubIoWords := List.range (11 * C) ++ ((List.range m).flatMap (fun i => ((sumWords C).used.idx :: (sumWords C).digests.indices).map (· + i * stride C)) ++
    (List.range (11 * C)).map (m * stride C + ·))
  andRows := []
  blocks := [sumBlock C m]

/-- What the receiver lays before a custodian's proof: nothing yet; of each provider whether it is there, and its digests; and the sum. -/
def sumPub (C m : Nat) (used : Nat → Bool) (digests : Nat → List Word) (total : List Word) : List Word :=
  List.replicate (11 * C) 0#64 ++ ((List.range m).flatMap (fun i => ones (used i) :: digests i) ++ total)

/-- What a provider's part of a custodian's trace has. -/
def SumAt (C : Nat) (used : Bool) (digests : List Word) (r : Nat → Word) (salts : Nat → List Word) : Prop :=
  (used = true → ∀ c < C, digestAt digests c = pieceSeal r c (salts c)) ∧ (used = false → ∀ k < 11 * C, r k = 0#64)

theorem sumBody_sound (w : Nat → Word) (C next : Nat) (p : SumPub C) : SlabSound w (sumBody C next p) fun _ => ∃ r : Nat → Word,
    (p.used.val w = 0#64 ∨ p.used.val w = BitVec.allOnes 64) ∧
    (p.used.val w = BitVec.allOnes 64 → ∀ c < C, ∃ salt, digestAt (p.digests.vals w) c = pieceSeal r c salt) ∧
    (p.used.val w = 0#64 → ∀ k < 11 * C, r k = 0#64) ∧ ∀ k < 11 * C, w (next + k) = w k + r k := by
  unfold sumBody
  apply (assertBoolW_sound w p.used).step; intro _ hbool
  apply (allocPrivVec_sound w _).step; intro r _
  apply (assertZeroWhenMaskZeroVec_sound w p.used r).step; intro _ none
  apply (foldRangeM_sound (w := w) C () _ (fun i _ => p.used.val w = BitVec.allOnes 64 → ∀ c < i, ∃ salt, digestAt (p.digests.vals w) c =
    pieceSeal (fun k => (nth r k).val w) c salt) (fun _ _ h => absurd h (Nat.not_lt_zero _)) fun c _ hc inv => ?_).step
  · intro _ hseals
    refine (foldRangeM_sound (w := w) (11 * C) () _ (fun i _ => ∀ k < i, w (next + k) = w k + (nth r k).val w) (fun _ h => absurd h (Nat.not_lt_zero _))
      fun k _ _ inv => ?_).weaken fun _ hsum => ⟨fun k => (nth r k).val w, hbool, hseals, fun z k hk => ?_, hsum⟩
    · apply (addModW_sound w _ _).step; intro s hs
      refine (assertEqW_sound w _ _).weaken fun _ h j hj => ?_
      by_cases e : j = k
      · subst e
        have : w (next + j) = s.val w := h.symm
        rw [this, hs]; rfl
      · exact inv j (by omega)
    · show (nth r k).val w = 0#64
      rw [nth_val r w hk, none z]
      simp [List.getD_eq_getElem?_getD, hk]
  · apply (allocPrivVec_sound w 4).step; intro salt _
    apply (seal50W_sound w _ _ _).step; intro d hd
    refine (assertGatedEqVec_sound w p.used _ _).weaken fun _ h on c' hc' => ?_
    by_cases e : c' = c
    · subst e
      refine ⟨salt.vals w, ?_⟩
      rw [← slice_digest p.digests w (by omega), h on, hd, WVec.vals_append, slice_vals]; rfl
    · exact inv on c' (by omega)

/-- A builder that multiplies nothing. -/
def Quiet {α : Type} (m : SlabM α) : Prop := ∀ s, (m.run s).2.mulRowsRev = s.mulRowsRev

theorem Quiet.bind {α β : Type} {m : SlabM α} {k : α → SlabM β} (hm : Quiet m) (hk : ∀ a, Quiet (k a)) : Quiet (m >>= k) := fun s => by
  rw [SlabM.run_bind, hk, hm]

theorem Quiet.fold {α : Type} (init : α) {body : Nat → α → SlabM α} (h : ∀ t a, Quiet (body t a)) : ∀ d, Quiet (foldRangeM d init body)
  | 0 => fun _ => rfl
  | d + 1 => (Quiet.fold init h d).bind fun a => h d a

theorem addModW_quiet (a b : WWord) : Quiet (addModW a b) := fun _ => rfl

theorem sumBody_quiet (C next : Nat) (p : SumPub C) : Quiet (sumBody C next p) :=
  .bind (fun _ => rfl) fun _ => .bind (fun _ => rfl) fun _ => .bind (fun _ => rfl) fun _ =>
    .bind (.fold _ (fun _ _ => .bind (fun _ => rfl) fun _ => .bind (fun _ => rfl) fun _ => fun _ => rfl) _) fun _ =>
      .fold _ (fun _ _ => .bind (addModW_quiet _ _) fun _ => fun _ => rfl) _

theorem stride_above (C : Nat) : 18 * C + 1 ≤ stride C := by
  have := ((sumBody C 0 (sumWords C)).lawful ((allocSumPub C).run (sumStart C)).2).next_le
  have at_ : ((allocSumPub C).run (sumStart C)).2.nextWord = 11 * C + 1 + 7 * C := rfl
  rw [at_] at this
  show _ ≤ (sumRun C 0).nextWord
  unfold sumRun; omega

theorem sumWords_below (C : Nat) : ∀ x ∈ (sumWords C).used.idx :: (sumWords C).digests.indices, x < stride C := fun x hx => by
  have := stride_above C
  rcases List.mem_cons.1 hx with rfl | hx
  · show 11 * C < _; omega
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    have e : (sumWords C).digests.words = allocRangeWords (11 * C + 1) (7 * C) := rfl
    have hk' : k < 7 * C := by rwa [(sumWords C).digests.len_eq] at hk
    have : (sumWords C).digests.words[k] = ⟨11 * C + 1 + k⟩ := by
      simp only [e]; exact allocRangeWords_getElem _ _ _ _
    rw [this]; show 11 * C + 1 + k < _; omega

theorem flatMap_inj {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, (f x).length = (g x).length) → l.flatMap f = l.flatMap g → ∀ x ∈ l, f x = g x
  | [], _, _, _, h => absurd h List.not_mem_nil
  | y :: l, len, h, x, hx => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h₁, h₂⟩ := List.append_inj h (len y List.mem_cons_self)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h₁
    · exact flatMap_inj (fun z hz => len z (List.mem_cons_of_mem _ hz)) h₂ x hx

/-- **A satisfying trace is a sum**: the total is that of pieces with the digests of those providers that are there. Nothing is assumed of the hash. -/
theorem sumCircuit_sound {C m : Nat} {used : Nat → Bool} {digests : Nat → List Word} {total : List Word} (len : ∀ i < m, (digests i).length = 7 * C)
    {w : Nat → Word} (sat : (sumCircuit C m).Sat (sumPub C m used digests total) w) :
    ∃ (r : Nat → Nat → Word) (salts : Nat → Nat → List Word), (∀ i < m, SumAt C (used i) (digests i) (r i) (salts i)) ∧
      ∀ k < 11 * C, total.getD k 0#64 = sumW m fun i => r i k := by
  obtain ⟨io, blocks, _⟩ := (sat_iff_blocks _ _ _).1 sat
  have block := blocks _ (List.mem_singleton.2 rfl)
  -- The words of provider `i`.
  let at_ (i : Nat) : Nat → Word := (sumBlock C m).view i w
  have view : ∀ i k, k < stride C + 11 * C → at_ i k = w (k + i * stride C) := fun i k hk => by
    simp [at_, UniformRowBlock.view, sumBlock, List.getElem?_map, List.getElem?_range hk, BlockRef.value]
  have above := stride_above C
  have below := sumWords_below C
  have each := fun i (hi : i < m) => (sumBody_sound (at_ i) C (stride C) (sumWords C)).hold ((allocSumPub C).run (sumStart C)).2
    ⟨fun row hr => (block i hi).1 row (List.mem_reverse.2 hr), fun row hr => by
      rw [sumBody_quiet] at hr; exact absurd hr List.not_mem_nil⟩
  change sumPub C m used digests total = _ at io
  simp only [sumPub, sumCircuit, List.map_append] at io
  obtain ⟨zeros, io⟩ := List.append_inj io (by simp)
  have lens : ((List.range m).flatMap fun i => ones (used i) :: digests i).length =
      (((List.range m).flatMap fun i => ((sumWords C).used.idx :: (sumWords C).digests.indices).map (· + i * stride C)).map w).length := by
    simp only [List.length_map, List.length_flatMap, List.length_cons, WVec.indices_length]
    congr 1
    exact List.map_congr_left fun i hi => by rw [len i (List.mem_range.1 hi)]
  obtain ⟨mid, last⟩ := List.append_inj io lens
  rw [List.map_flatMap] at mid
  have mine := flatMap_inj (fun i hi => by simp [len i (List.mem_range.1 hi)]) mid
  let r (i : Nat) : Nat → Word := if hi : i < m then Classical.choose (each i hi) else fun _ => 0#64
  have spec := fun i (hi : i < m) => Classical.choose_spec (each i hi)
  have r_eq : ∀ i (hi : i < m), r i = Classical.choose (each i hi) := fun i hi => dite_eq_left hi
  have pubs : ∀ i < m, (sumWords C).used.val (at_ i) = ones (used i) ∧ (sumWords C).digests.vals (at_ i) = digests i := fun i hi => by
    have h := mine i (List.mem_range.2 hi)
    simp only [List.map_cons, List.cons.injEq, List.map_map] at h
    constructor
    · rw [h.1]; exact view i _ (by have := below _ List.mem_cons_self; omega)
    · rw [h.2, ← WVec.map_indices]
      exact List.map_congr_left fun x hx => view i x (by have := below x (List.mem_cons_of_mem _ hx); omega)
  have sums : ∀ n ≤ m, ∀ k < 11 * C, w (k + n * stride C) = sumW n fun i => r i k := by
    intro n
    induction n with
    | zero =>
      intro _ k hk
      have := congrArg (fun l : List Word => l.getD k 0#64) zeros
      simpa [List.getD_eq_getElem?_getD, hk, sumW, List.getElem?_map, List.getElem?_range hk] using this.symm
    | succ n ih =>
      intro hn k hk
      have h := (spec n (by omega)).2.2.2 k hk
      rw [view n k (by omega), view n _ (by omega), ih (by omega) k hk] at h
      simp only [sumW]
      rw [r_eq n (by omega), ← h]
      congr 1; rw [Nat.add_mul]; omega
  have opened : ∀ i c, ∃ salt, i < m → used i = true → c < C → digestAt (digests i) c = pieceSeal (r i) c salt := fun i c => by
    by_cases h : i < m ∧ used i = true ∧ c < C
    · obtain ⟨hi, on, hc⟩ := h
      have mine := spec i hi
      rw [← r_eq i hi, (pubs i hi).1, (pubs i hi).2, on] at mine
      obtain ⟨salt, h⟩ := mine.2.1 rfl c hc
      exact ⟨salt, fun _ _ _ => h⟩
    · exact ⟨[], fun a b c => absurd ⟨a, b, c⟩ h⟩
  refine ⟨r, fun i c => Classical.choose (opened i c), fun i hi => ⟨fun on c hc => Classical.choose_spec (opened i c) hi on hc, fun off k hk => ?_⟩, fun k hk => ?_⟩
  · rw [r_eq i hi]
    exact (spec i hi).2.2.1 (by rw [(pubs i hi).1, off]; rfl) k hk
  · have := congrArg (fun l : List Word => l.getD k 0#64) last
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some] at this
    rw [List.getD_eq_getElem?_getD, this, Nat.add_comm, sums m (Nat.le_refl _) k hk]

/-! ## Which ones are emitted -/

/-- The shapes of the providers' circuits, each with the pieces it is for: three for any two of three custodians, ten for any three of five. -/
def planShapes : List (Shape × Nat) := [(⟨3, 2⟩, 3), (⟨4, 3⟩, 3), (⟨4, 3⟩, 10), (⟨24, 3⟩, 3)]

/-- The seals of a piece and the providers of the custodians' circuits. -/
def sumShapes : List (Nat × Nat) := [(1, 4), (1, 32), (1, 256), (3, 4), (3, 32), (3, 256)]

/-- Each shape has the circuit that `planCircuit_sound` and `serves_of_words` are of, and a custodian's for its seals. -/
theorem shapes_table : planShapes.all (fun x => decide (0 < x.1.T ∧ x.1.T ≤ 64 ∧ 0 < x.1.B) && sumShapes.any fun y => y.1 == x.1.seals) &&
    sumShapes.all (fun y => decide (y.2 ≤ most)) = true := by decide

#assert_std_axioms bitMaskW_sound addModW_sound oneHotW_sound pickW_sound stepsW_sound costsW_sound bellW_sound periodW_sound planCircuit_sound sumCircuit_sound shapes_table

end PanZk.Zkvm.SolanaSquared.ShieldedDispatch
