-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.InferenceGateCircuit
import PanZk.Zkvm.SolanaSquaredBook.Refine

/-!
# The way out of a gate always has a witness

`fallback_complete`: for every pending cell past its deadline, the statement of its fallback satisfies `fallbackCircuit`,
whatever the transaction is. With the soundness of `InferenceGateCircuit` and a proof system that is sound and complete
for the three circuits (`GateProofs`, of the proofs an action shows), the kernel theorems of `InferenceActionGate` hold of this gate with no
hypothesis about a circuit:

* `gate_release` identifies the accepted debit and the payment message. `gate_release_lands`: the recipient then has the amount, at an address
  with an account or without one. It takes of the verifier of writes that it replays messages (`Replays`), as `evidence::rerun` does.
* `gate_fallback` constructs a fresh transaction for a late cell when a reserved name is
  available and the slot fits the circuit. `kernel_fallback` obtains one from gate-only
  legacy messages with distinct 64-bit nonces, or exhibits a collision in that list.

The trace is built gadget by gadget (`Can`): each row defines its word from words before it, so a trace of what was built
so far extends to the next.
-/

namespace PanZk.Zkvm.InferenceGateComplete
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak
open PanZk.Keccak.TurboShake50Slab
open PanZk.Keccak.Keccak256Slab (andRow_sat_iff)
open PanZk.Zkvm.WithdrawalScreen PanZk.Zkvm.InferenceGateCell PanZk.Zkvm.InferenceGateCircuit
set_option autoImplicit false

/-! ## Traces that extend -/

/-- `w'` keeps the first `n` words of `w`. -/
def Ext (n : Nat) (w w' : Nat → BitVec 64) : Prop := ∀ i, i < n → w' i = w i

theorem Ext.trans {n m : Nat} {a b c : Nat → BitVec 64} (h : Ext n a b) (h' : Ext m b c) (hm : n ≤ m) : Ext n a c :=
  fun i hi => (h' i (by omega)).trans (h i hi)

theorem eval_ext {n : Nat} {w w' : Nat → BitVec 64} (h : Ext n w w') {l : SlabLin} (hl : l.Bounded n) : l.eval w' = l.eval w := by
  rw [eval_eq, eval_eq]; congr 1
  have : ∀ ts : List (Nat × SlabShiftOp), (∀ t ∈ ts, t.1 < n) → termsXor w' ts = termsXor w ts := by
    intro ts
    induction ts with
    | nil => intro _; rfl
    | cons t ts ih =>
      intro ht
      rw [termsXor_cons, termsXor_cons, ih fun t h => ht t (List.mem_cons_of_mem _ h), h t.1 (ht t List.mem_cons_self)]
  exact this _ hl

theorem sat_ext {n : Nat} {w w' : Nat → BitVec 64} (h : Ext n w w') {r : SlabAndRow} (hr : r.Bounded n) : r.Sat w' ↔ r.Sat w := by
  unfold SlabAndRow.Sat; rw [eval_ext h hr.1, eval_ext h hr.2.1, eval_ext h hr.2.2]

/-- `w` satisfies what was built, which speaks of allocated words only. -/
structure Fine (w : Nat → BitVec 64) (s : SlabSt) : Prop where
  sat : ∀ r ∈ s.rowsRev, r.Sat w
  bound : ∀ r ∈ s.rowsRev, r.Bounded s.nextWord
  nomul : s.mulRowsRev = []

/-- A trace of `s` extends to one of what `m` builds after it, with `P` of the result. -/
def Can {α : Type} (m : SlabM α) (s : SlabSt) (w : Nat → BitVec 64) (P : α → SlabSt → (Nat → BitVec 64) → Prop) : Prop :=
  ∃ w', Ext s.nextWord w w' ∧ Fine w' (m.run s).2 ∧ P (m.run s).1 (m.run s).2 w'

theorem Can.step {α β : Type} {m : SlabM α} {f : α → SlabM β} {s : SlabSt} {w : Nat → BitVec 64} {P : α → SlabSt → (Nat → BitVec 64) → Prop}
    {Q : β → SlabSt → (Nat → BitVec 64) → Prop} (h : Can m s w P)
    (k : ∀ a s' w', s.nextWord ≤ s'.nextWord → Ext s.nextWord w w' → Fine w' s' → P a s' w' → Can (f a) s' w' Q) : Can (m >>= f) s w Q := by
  obtain ⟨w', e, g, p⟩ := h
  have le := (m.lawful s).next_le
  obtain ⟨w'', e', g', q⟩ := k _ _ _ le e g p
  exact ⟨w'', e.trans e' le, g', q⟩

theorem Can.mono {α : Type} {m : SlabM α} {s : SlabSt} {w : Nat → BitVec 64} {P Q : α → SlabSt → (Nat → BitVec 64) → Prop} (h : Can m s w P)
    (k : ∀ a s' w', Ext s.nextWord w w' → P a s' w' → Q a s' w') : Can m s w Q := by
  obtain ⟨w', e, g, p⟩ := h; exact ⟨w', e, g, k _ _ _ e p⟩

variable {s : SlabSt} {w : Nat → BitVec 64}

theorem can_pure {α : Type} {a : α} {P : α → SlabSt → (Nat → BitVec 64) → Prop} (g : Fine w s) (h : P a s w) : Can (pure a) s w P :=
  ⟨w, fun _ _ => rfl, g, h⟩

theorem can_rows (g : Fine w s) {rs : List SlabAndRow} (hb : ∀ r ∈ rs, r.Bounded s.nextWord) (hs : ∀ r ∈ rs, r.Sat w) :
    Can (emitRows rs) s w (fun _ s' w' => s'.nextWord = s.nextWord ∧ w' = w) :=
  ⟨w, fun _ _ => rfl, ⟨fun r hr => (List.mem_append.mp hr).elim (fun h => hs r (List.mem_reverse.mp h)) (g.sat r),
    fun r hr => (List.mem_append.mp hr).elim (fun h => hb r (List.mem_reverse.mp h)) (g.bound r), g.nomul⟩, rfl, rfl⟩

theorem can_row (g : Fine w s) {r : SlabAndRow} (hb : r.Bounded s.nextWord) (hs : r.Sat w) :
    Can (emitRow r) s w (fun _ s' w' => s'.nextWord = s.nextWord ∧ w' = w) :=
  ⟨w, fun _ _ => rfl, ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hs) (g.sat x),
    fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hb) (g.bound x), g.nomul⟩, rfl, rfl⟩

/-- More words, with any values. -/
theorem Fine.more (g : Fine w s) {w' : Nat → BitVec 64} (e : Ext s.nextWord w w') {s' : SlabSt} (hr : s'.rowsRev = s.rowsRev)
    (hm : s'.mulRowsRev = s.mulRowsRev) (hn : s.nextWord ≤ s'.nextWord) : Fine w' s' where
  sat := fun r h => (sat_ext e (g.bound r (hr ▸ h))).2 (g.sat r (hr ▸ h))
  bound := fun r h => andRow_bounded_mono (g.bound r (hr ▸ h)) hn
  nomul := hm.trans g.nomul

def upd (w : Nat → BitVec 64) (n : Nat) (v : BitVec 64) : Nat → BitVec 64 := fun i => if i = n then v else w i

theorem upd_ext (w : Nat → BitVec 64) (n : Nat) (v : BitVec 64) : Ext n w (upd w n v) := fun i hi => by
  unfold upd; rw [ite_eq_right (by omega)]

/-- A word may be given any value. -/
theorem can_word (g : Fine w s) (v : BitVec 64) :
    Can allocPrivWord s w (fun x s' w' => x.idx < s'.nextWord ∧ x.val w' = v) :=
  ⟨upd w s.nextWord v, upd_ext _ _ _, g.more (upd_ext _ _ _) rfl rfl (Nat.le_succ _), Nat.lt_succ_self _, by simp [allocPrivWord, WWord.val, upd]⟩

/-- A word defined by a row that some value satisfies. -/
theorem can_def (g : Fine w s) {row : WWord → SlabAndRow} (v : BitVec 64) (hb : (row ⟨s.nextWord⟩).Bounded (s.nextWord + 1))
    (hs : (row ⟨s.nextWord⟩).Sat (upd w s.nextWord v)) : Can (defW row) s w (fun x s' w' => x.idx < s'.nextWord ∧ x.val w' = v) := by
  refine ⟨upd w s.nextWord v, upd_ext _ _ _, ?_, Nat.lt_succ_self _, by simp [defW, allocPrivWord, WWord.val, upd]⟩
  have g1 := g.more (s' := (allocPrivWord.run s).2) (upd_ext w s.nextWord v) rfl rfl (Nat.le_succ _)
  exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hs) (g1.sat x),
    fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hb) (g1.bound x), g1.nomul⟩

theorem lin_bounded {x : WWord} {n : Nat} (h : x.idx < n) : x.lin.Bounded n := bounded_word h

theorem can_lin (g : Fine w s) {l : SlabLin} (hl : l.Bounded s.nextWord) :
    Can (linW l) s w (fun x s' w' => x.idx < s'.nextWord ∧ x.val w' = l.eval w) := by
  refine can_def g _ ⟨bounded_zero _, bounded_zero _, bounded_xor (bounded_word (Nat.lt_succ_self _)) (lin_bounded_mono hl (Nat.le_succ _))⟩ ?_
  rw [eqLin_sat_iff, eval_ext (upd_ext w _ _) hl]
  show (SlabLin.word s.nextWord).eval _ = _
  rw [eval_word]; simp [upd]

theorem can_and (g : Fine w s) {a b : SlabLin} (ha : a.Bounded s.nextWord) (hb : b.Bounded s.nextWord) :
    Can (andW a b) s w (fun x s' w' => x.idx < s'.nextWord ∧ x.val w' = a.eval w &&& b.eval w) := by
  refine can_def g _ ⟨lin_bounded_mono ha (Nat.le_succ _), lin_bounded_mono hb (Nat.le_succ _), bounded_word (Nat.lt_succ_self _)⟩ ?_
  rw [andRow_sat_iff, eval_ext (upd_ext w _ _) ha, eval_ext (upd_ext w _ _) hb]
  show (SlabLin.word s.nextWord).eval _ = _
  rw [eval_word]; simp [upd]

/-! ## The adder -/

theorem carryEq_add (x y : BitVec 64) : carryEq x y (x + y) := by
  unfold carryEq
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have sb : ∀ j, j < 64 → (x + y).getLsbD j = (x.getLsbD j ^^ (y.getLsbD j ^^ BitVec.carry j x y false)) := fun j hj => BitVec.getLsbD_add hj ..
  cases i with
  | zero =>
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shl1_bit_zero, BitVec.getLsbD_zero, sb 0 (by omega), BitVec.carry_zero]
    cases x.getLsbD 0 <;> cases y.getLsbD 0 <;> rfl
  | succ i =>
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shl1_bit_succ _ _ hi, BitVec.getLsbD_zero, sb i (by omega), sb (i + 1) hi, BitVec.carry_succ]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases x.getLsbD (i + 1) <;> cases y.getLsbD (i + 1) <;> cases BitVec.carry i x y false <;> rfl

def OpdIn (o : Opd) (n : Nat) : Prop := ∀ t ∈ o.ts, t.1 < n

theorem OpdIn.lin {o : Opd} {n : Nat} (h : OpdIn o n) (k : Fin 2) : (o.lin k).Bounded n := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact h u hu

theorem opd_word {x : WWord} {n : Nat} (h : x.idx < n) (k : Fin 64) : OpdIn (.word x k) n := by
  intro t ht; have : t = (x.idx, k) := by simpa [Opd.word] using ht
  rw [this]; exact h

theorem opd_const (c : BitVec 64) (n : Nat) : OpdIn (.const c) n := by intro t ht; cases ht

theorem can_add (g : Fine w s) {a b : Opd} (ha : OpdIn a s.nextWord) (hb : OpdIn b s.nextWord) :
    Can (addW a b) s w (fun x s' w' => x.idx < s'.nextWord ∧ x.val w' = a.val w + b.val w) := by
  have m : ∀ {o : Opd} (_ : OpdIn o s.nextWord) (k : Fin 2), (o.lin k).Bounded (s.nextWord + 1) := fun h k => lin_bounded_mono (h.lin k) (Nat.le_succ _)
  have z : ∀ k, ((Opd.word ⟨s.nextWord⟩).lin k).Bounded (s.nextWord + 1) := fun k => (opd_word (x := ⟨s.nextWord⟩) (Nat.lt_succ_self _) 0).lin k
  refine can_def g _ ⟨bounded_xor (m hb 1) (z 1), bounded_xor (m ha 1) (z 1),
    bounded_xor (bounded_xor (bounded_xor (m ha 1) (m hb 1)) (z 1)) (bounded_xor (bounded_xor (m ha 0) (m hb 0)) (z 0))⟩ ?_
  have ea := fun k => eval_ext (upd_ext w s.nextWord (a.val w + b.val w)) (ha.lin k)
  have eb := fun k => eval_ext (upd_ext w s.nextWord (a.val w + b.val w)) (hb.lin k)
  have es : (Opd.word ⟨s.nextWord⟩).val (upd w s.nextWord (a.val w + b.val w)) = a.val w + b.val w := by
    rw [Opd.val_word]; simp [WWord.val, upd]
  have c := carryEq_add (a.val w) (b.val w)
  unfold carryEq at c
  simp only [SlabAndRow.Sat, eval_xor, ea, eb]
  simp only [Opd.eval_lin, es, Fin.val_zero, Fin.val_one, BitVec.shiftLeft_zero]
  exact c

theorem opd_not {o : Opd} {n : Nat} (h : OpdIn o n) : OpdIn o.not n := h

theorem can_le (g : Fine w s) {a b : Opd} (ha : OpdIn a s.nextWord) (hb : OpdIn b s.nextWord) {x y : Nat} (ea : a.val w = BitVec.ofNat 64 x)
    (eb : b.val w = BitVec.ofNat 64 y) (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) :
    Can (leW a b) s w (fun m s' w' => m.Bounded s'.nextWord ∧ m.eval w' = maskOf (decide (x ≤ y))) := by
  obtain ⟨w', e, g', h1, h2⟩ : Can (leW a b) s w (fun m s' _ => m.Bounded s'.nextWord ∧ True) := by
    unfold leW
    refine (can_add g ha (opd_not hb)).step fun d s' w' _ _ g' h => can_pure g' ⟨bounded_shift h.1 _, trivial⟩
  refine ⟨w', e, g', h1, ?_⟩
  have v : ∀ {o : Opd}, OpdIn o s.nextWord → o.val w' = o.val w := fun h => eval_ext e (h.lin 0)
  exact (leW_sound w' a b x y ((v ha).trans ea) ((v hb).trans eb) hx hy).hold s ⟨g'.sat, by rw [g'.nomul]; intro r hr; cases hr⟩

/-! ## The digest -/

theorem limbLin_bounded {pfx sfx : List UInt8} {ms : List Nat} {last g n : Nat} (h : ∀ i ∈ ms, i < n) : (limbLin pfx sfx ms last g).Bounded n :=
  fun _ ht => h _ (absorbTerms_fst g ms pfx.length _ ht)

theorem startLin_bounded {pfx sfx : List UInt8} {ms : List Nat} {last k : Nat} {prev : Option Nat} {j n : Nat} (h : ∀ i ∈ ms, i < n)
    (hp : ∀ b, prev = some b → b + 325 ≤ n) (hj : j < 25) : (startLin pfx sfx ms last k prev j).Bounded n := by
  have p : (match prev with | none => SlabLin.zero | some b => SlabLin.word (b + 300 + j)).Bounded n := by
    cases prev with
    | none => exact bounded_zero _
    | some b => exact bounded_word (by have := hp b rfl; omega)
  unfold startLin
  dsimp only
  split
  · exact bounded_xor p (limbLin_bounded h)
  · exact p

theorem block_bounded {pfx sfx : List UInt8} {ms : List Nat} {last k : Nat} {prev : Option Nat} {base : Nat} (h : ∀ i ∈ ms, i < base)
    (hp : ∀ b, prev = some b → b + 325 ≤ base) : ∀ r ∈ blockRows pfx sfx ms last k prev base, r.Bounded (base + 325) := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    have hj := List.mem_range.mp hj
    exact ⟨bounded_zero _, bounded_zero _, bounded_xor (bounded_word (by omega)) (lin_bounded_mono (startLin_bounded h hp hj) (by omega))⟩
  · exact emitTurboShake12OneBlock_bounded (Nat.le_refl _) r hr

/-- One block's trace. -/
def blockTrace (w : Nat → BitVec 64) (start : Nat → BitVec 64) (base : Nat) : Nat → BitVec 64 := fun i =>
  if base ≤ i ∧ i < base + 325 then keccakRounds ((i - base) / 25) start ((i - base) % 25) else w i

theorem blockTrace_at (w start : Nat → BitVec 64) (base n i : Nat) (hn : n ≤ 12) (hi : i < 25) :
    blockTrace w start base (base + 25 * n + i) = keccakRounds n start i := by
  unfold blockTrace
  rw [ite_eq_left ⟨by omega, by omega⟩, show base + 25 * n + i - base = 25 * n + i by omega, show (25 * n + i) / 25 = n by omega,
    show (25 * n + i) % 25 = i by omega]

theorem can_block (w : Nat → BitVec 64) {pfx sfx : List UInt8} {ms : List Nat} {last k : Nat} {prev : Option Nat} {base : Nat} (h : ∀ i ∈ ms, i < base)
    (hp : ∀ b, prev = some b → b + 325 ≤ base) : ∃ w', Ext base w w' ∧ ∀ r ∈ blockRows pfx sfx ms last k prev base, r.Sat w' := by
  let start : Nat → BitVec 64 := fun j => (startLin pfx sfx ms last k prev j).eval w
  have e : Ext base w (blockTrace w start base) := fun i hi => by unfold blockTrace; rw [ite_eq_right (by omega)]
  refine ⟨_, e, fun r hr => ?_⟩
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    have hj := List.mem_range.mp hj
    rw [eqLin_sat_iff, eval_word, eval_ext e (startLin_bounded h hp hj)]
    have := blockTrace_at w start base 0 j (by decide) hj
    rw [Nat.mul_zero, Nat.add_zero] at this
    rw [this]; rfl
  · refine (turboShake12OneBlock_sat_iff base _).2 (fun n hn i hi => ?_) r hr
    rw [blockTrace_at _ _ _ _ _ (by omega) hi, keccakRounds_succ]
    exact keccakRoundBV_congr _ (fun j hj => (blockTrace_at _ _ _ _ _ (by omega) hj).symm) i

theorem can_blocks {pfx sfx : List UInt8} {ms : List Nat} {last : Nat} : ∀ (n k : Nat) (prev : Option Nat) (base : Nat) (w : Nat → BitVec 64),
    (∀ i ∈ ms, i < base) → (∀ b, prev = some b → b + 325 ≤ base) →
    ∃ w', Ext base w w' ∧ ∀ r ∈ allRows pfx sfx ms last n k prev base, r.Sat w' ∧ r.Bounded (base + 325 * n)
  | 0, _, _, _, w, _, _ => ⟨w, fun _ _ => rfl, fun _ h => by cases h⟩
  | n + 1, k, prev, base, w, h, hp => by
    obtain ⟨w1, e1, s1⟩ := can_block w (last := last) (k := k) (pfx := pfx) (sfx := sfx) h hp
    obtain ⟨w2, e2, s2⟩ := can_blocks (pfx := pfx) (sfx := sfx) (last := last) n (k + 1) (some base) (base + 325) w1 (fun i hi => by have := h i hi; omega)
      (fun b hb => by cases hb; exact Nat.le_refl _)
    refine ⟨w2, e1.trans e2 (by omega), fun r hr => ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · have b := block_bounded (last := last) (k := k) (pfx := pfx) (sfx := sfx) h hp r hr
      exact ⟨(sat_ext e2 b).2 (s1 r hr), andRow_bounded_mono b (by omega)⟩
    · have b := s2 r hr
      exact ⟨b.1, andRow_bounded_mono b.2 (by omega)⟩

/-- Every message has its digest. -/
theorem can_turbo (g : Fine w s) {m : Nat} (pfx : List UInt8) (msg : WVec m) (sfx : List UInt8) (hm : ∀ i ∈ msg.indices, i < s.nextWord) :
    Can (turbo50W pfx msg sfx) s w (fun o s' w' => (∀ x ∈ o.words, x.idx < s'.nextWord) ∧ o.vals w' = turbo50 (pfx ++ ((msg.vals w).flatMap le8 ++ sfx))) := by
  let len := pfx.length + (8 * m + sfx.length)
  let n := len / 136
  obtain ⟨w1, e1, s1⟩ := can_blocks (pfx := pfx) (sfx := sfx) (last := lastByte len) (n + 1) 0 none s.nextWord w hm (fun b hb => by cases hb)
  let tail := s.nextWord + 325 * (n + 1)
  have lt : ∀ q, s.nextWord + 325 * q + 300 + 6 < s.nextWord + 325 * (q + 1) := fun q => by omega
  let w2 := upd w1 tail (w1 (s.nextWord + 325 * n + 300 + 6) &&& 0xFFFF#64)
  have e2 : Ext tail w1 w2 := upd_ext _ _ _
  have e : Ext s.nextWord w w2 := e1.trans e2 (by show s.nextWord ≤ s.nextWord + 325 * (n + 1); omega)
  have fine : Fine w2 ((turbo50W pfx msg sfx).run s).2 := by
    have rows : ∀ r ∈ allRows pfx sfx msg.indices (lastByte len) (n + 1) 0 none s.nextWord ++
        [⟨SlabLin.word (s.nextWord + 325 * n + 300 + 6), SlabLin.const 0xFFFF#64, SlabLin.word tail⟩], r.Sat w2 ∧ r.Bounded (tail + 1) := by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · have b := s1 r hr
        exact ⟨(sat_ext e2 b.2).2 b.1, andRow_bounded_mono b.2 (Nat.le_succ _)⟩
      · have : r = ⟨SlabLin.word (s.nextWord + 325 * n + 300 + 6), SlabLin.const 0xFFFF#64, SlabLin.word tail⟩ := by simpa using hr
        subst this
        refine ⟨(andRow_sat_iff _ _ _ _).2 ?_, bounded_word (Nat.lt_succ_of_lt (lt n)), bounded_const _ _, bounded_word (Nat.lt_succ_self _)⟩
        rw [eval_word, eval_word, eval_const, e2 (s.nextWord + 325 * n + 300 + 6) (lt n)]
        show (if tail = tail then w1 (s.nextWord + 325 * n + 300 + 6) &&& 0xFFFF#64 else w1 tail) = _
        rw [ite_eq_left rfl]
    refine ⟨fun r hr => ?_, fun r hr => ?_, g.nomul⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact (rows r (List.mem_reverse.mp hr)).1
      · exact (sat_ext e (g.bound r hr)).2 (g.sat r hr)
    · rcases List.mem_append.mp hr with hr | hr
      · exact (rows r (List.mem_reverse.mp hr)).2
      · exact andRow_bounded_mono (g.bound r hr) (by show s.nextWord ≤ s.nextWord + 325 * (n + 1) + 1; omega)
  refine ⟨w2, e, fine, ?_, ?_⟩
  · intro x hx
    simp only [turbo50W, List.mem_cons, List.not_mem_nil, or_false] at hx
    show x.idx < s.nextWord + 325 * ((pfx.length + (8 * m + sfx.length)) / 136 + 1) + 1
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  · have v : msg.vals w2 = msg.vals w := by
      rw [← WVec.map_indices, ← WVec.map_indices]
      exact List.map_congr_left fun i hi => e i (hm i hi)
    rw [← v]
    exact (turbo50W_sound w2 pfx msg sfx).hold s ⟨fine.sat, by rw [fine.nomul]; intro r hr; cases hr⟩

/-! ## The fallback's trace -/

theorem val_ext {n : Nat} {w w' : Nat → BitVec 64} (e : Ext n w w') {x : WWord} (h : x.idx < n) : x.val w' = x.val w := e _ h

theorem vals_ext {n k : Nat} {w w' : Nat → BitVec 64} (e : Ext n w w') {v : WVec k} (h : ∀ x ∈ v.words, x.idx < n) : v.vals w' = v.vals w :=
  List.map_congr_left fun x hx => e _ (h x hx)

/-- The wires of a statement and a cell, in place. -/
structure Placed (p : Pubs) (c : Wires) (n : Nat) : Prop where
  before : ∀ x ∈ p.before.words, x.idx < n
  after : ∀ x ∈ p.after.words, x.idx < n
  slot : p.slot.idx < n
  paid : p.paid.idx < n
  r : ∀ x ∈ c.r.words, x.idx < n
  amount : c.amount.idx < n
  balance : c.balance.idx < n
  isNew : c.isNew.idx < n
  queuedAt : c.queuedAt.idx < n
  deadline : c.deadline.idx < n

theorem Placed.mono {p : Pubs} {c : Wires} {n m : Nat} (h : Placed p c n) (hm : n ≤ m) : Placed p c m where
  before := fun x hx => Nat.lt_of_lt_of_le (h.before x hx) hm
  after := fun x hx => Nat.lt_of_lt_of_le (h.after x hx) hm
  slot := Nat.lt_of_lt_of_le h.slot hm
  paid := Nat.lt_of_lt_of_le h.paid hm
  r := fun x hx => Nat.lt_of_lt_of_le (h.r x hx) hm
  amount := Nat.lt_of_lt_of_le h.amount hm
  balance := Nat.lt_of_lt_of_le h.balance hm
  isNew := Nat.lt_of_lt_of_le h.isNew hm
  queuedAt := Nat.lt_of_lt_of_le h.queuedAt hm
  deadline := Nat.lt_of_lt_of_le h.deadline hm

theorem cell_ext {n : Nat} {w w' : Nat → BitVec 64} (e : Ext n w w') {p : Pubs} {c : Wires} (h : Placed p c n) (u s r : BitVec 64) :
    c.cell w' u s r = c.cell w u s r := by
  unfold Wires.cell
  rw [vals_ext e h.r, val_ext e h.amount, val_ext e h.balance, val_ext e h.isNew, val_ext e h.queuedAt, val_ext e h.deadline]

theorem can_small (g : Fine w s) {x : WWord} (hx : x.idx < s.nextWord) {k : Nat} (hk : k < 64) (h : (x.val w).toNat < 2 ^ k) :
    Can (assertShiftRightZeroW x k) s w (fun _ s' w' => s'.nextWord = s.nextWord ∧ w' = w) := by
  refine can_row g ⟨bounded_zero _, bounded_zero _, bounded_xor (bounded_shift hx _) (bounded_zero _)⟩ ?_
  have u : (UInt8.ofNat k).toNat = k := by rw [UInt8.toNat_ofNat']; omega
  rw [eqLin_sat_iff, WWord.eval_shift, eval_srl _ _ (by omega), u, eval_zero]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl

theorem can_eq (g : Fine w s) {a b : WWord} (ha : a.idx < s.nextWord) (hb : b.idx < s.nextWord) (h : a.val w = b.val w) :
    Can (assertEqW a b) s w (fun _ s' w' => s'.nextWord = s.nextWord ∧ w' = w) :=
  can_row g ⟨bounded_zero _, bounded_zero _, bounded_xor (bounded_word ha) (bounded_word hb)⟩ ((eqLin_sat_iff _ _ _).2 (by simpa using h))

theorem can_eqVec (g : Fine w s) {n : Nat} {a b : WVec n} (ha : ∀ x ∈ a.words, x.idx < s.nextWord) (hb : ∀ x ∈ b.words, x.idx < s.nextWord)
    (h : a.vals w = b.vals w) : Can (assertEqVec a b) s w (fun _ s' w' => s'.nextWord = s.nextWord ∧ w' = w) := by
  have key : ∀ (xs ys : List WWord), (∀ x ∈ xs, x.idx < s.nextWord) → (∀ x ∈ ys, x.idx < s.nextWord) → xs.map (·.val w) = ys.map (·.val w) →
      ∀ r ∈ (xs.zip ys).map (fun p => SlabAndRow.eqLin p.1.lin p.2.lin), r.Bounded s.nextWord ∧ r.Sat w := by
    intro xs
    induction xs with
    | nil => intro ys _ _ _ r hr; cases hr
    | cons x xs ih =>
      intro ys h1 h2 h3 r hr
      cases ys with
      | nil => cases hr
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at h3
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨⟨bounded_zero _, bounded_zero _, bounded_xor (bounded_word (h1 x List.mem_cons_self)) (bounded_word (h2 y List.mem_cons_self))⟩,
            (eqLin_sat_iff _ _ _).2 (by simpa using h3.1)⟩
        · exact ih ys (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) h3.2 r hr
  exact can_rows g (fun r hr => (key _ _ ha hb h r hr).1) fun r hr => (key _ _ ha hb h r hr).2

theorem can_open (g : Fine w s) {p : Pubs} {c : Wires} (pl : Placed p c s.nextWord) {u st r : WWord} (hu : u.idx < s.nextWord) (hst : st.idx < s.nextWord)
    (hr : r.idx < s.nextWord) {digest : WVec 7} (hd : ∀ x ∈ digest.words, x.idx < s.nextWord) {d : SolanaSquared.Digest} (ed : digest.vals w = d.toWords)
    (e : d = (c.cell w (u.val w) (st.val w) (r.val w)).digest) : Can (openW c u st r digest) s w (fun _ _ _ => True) := by
  unfold openW
  refine (can_turbo g cellFrame (c.msg u st r) [] fun i hi => ?_).step fun o s' w' le ex g' ⟨h1, h2⟩ => ?_
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    rcases List.mem_append.mp hx with hx | hx
    · exact pl.r x hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact pl.amount | exact pl.balance | exact pl.isNew | exact pl.queuedAt | exact pl.deadline | assumption
  · refine (can_eqVec g' h1 (fun x hx => Nat.lt_of_lt_of_le (hd x hx) le) ?_).mono fun _ _ _ _ _ => trivial
    rw [h2, vals_ext ex hd, ed, e, msg_vals]
    exact (toWords_ofList _).symm

/-- What the wires of a fallback carry. -/
structure Late (S : Setup) (w : Nat → BitVec 64) (p : Pubs) (c : Wires) (slot : Nat) (b : Cell) : Prop where
  cell : c.cell w 0#64 1#64 0#64 = b
  slotV : p.slot.val w = BitVec.ofNat 64 slot
  paid : p.paid.val w = 0#64
  before : p.before.vals w = b.digest.toWords
  after : p.after.vals w = (fallenCell S slot b).digest.toWords
  amount : (c.amount.val w).toNat < 2 ^ 48
  balance : (c.balance.val w).toNat < 2 ^ 56
  queued : (c.queuedAt.val w).toNat < 2 ^ 62
  deadline : (c.deadline.val w).toNat < 2 ^ 62
  slot_lt : slot < 2 ^ 62
  late : (c.deadline.val w).toNat < slot

theorem Late.ext {S : Setup} {n : Nat} {w w' : Nat → BitVec 64} (e : Ext n w w') {p : Pubs} {c : Wires} (pl : Placed p c n) {slot : Nat} {b : Cell}
    (h : Late S w p c slot b) : Late S w' p c slot b where
  cell := (cell_ext e pl _ _ _).trans h.cell
  slotV := (val_ext e pl.slot).trans h.slotV
  paid := (val_ext e pl.paid).trans h.paid
  before := (vals_ext e pl.before).trans h.before
  after := (vals_ext e pl.after).trans h.after
  amount := by rw [val_ext e pl.amount]; exact h.amount
  balance := by rw [val_ext e pl.balance]; exact h.balance
  queued := by rw [val_ext e pl.queuedAt]; exact h.queued
  deadline := by rw [val_ext e pl.deadline]; exact h.deadline
  slot_lt := h.slot_lt
  late := by rw [val_ext e pl.deadline]; exact h.late

theorem word_nat (x : WWord) (w : Nat → BitVec 64) : (Opd.word x).val w = BitVec.ofNat 64 (x.val w).toNat := by rw [Opd.val_word]; simp

theorem can_fallback (S : Setup) {p : Pubs} {c : Wires} {slot : Nat} {b : Cell} (g : Fine w s) (pl : Placed p c s.nextWord) (h : Late S w p c slot b) :
    Can (fallbackW S p c) s w (fun _ _ _ => True) := by
  have hs := h.slot_lt
  unfold fallbackW
  refine (can_lin g (bounded_const _ _)).step fun zero s1 w1 l1 e1 g1 ⟨i0, v0⟩ => ?_
  have pl1 := pl.mono l1; have h1 := h.ext e1 pl
  refine (can_lin g1 (bounded_const _ _)).step fun one s2 w2 l2 e2 g2 ⟨i1, v1⟩ => ?_
  have pl2 := pl1.mono l2; have h2 := h1.ext e2 pl1
  refine (can_lin g2 (bounded_const _ _)).step fun three s3 w3 l3 e3 g3 ⟨i3, v3⟩ => ?_
  have pl3 := pl2.mono l3; have h3 := h2.ext e3 pl2
  have z0 : zero.val w3 = 0#64 := (val_ext e3 (Nat.lt_of_lt_of_le i0 l2)).trans ((val_ext e2 i0).trans v0)
  have z1 : one.val w3 = 1#64 := (val_ext e3 i1).trans v1
  have z3 : three.val w3 = 3#64 := v3
  have i0 := Nat.lt_of_lt_of_le i0 (Nat.le_trans l2 l3)
  have i1 := Nat.lt_of_lt_of_le i1 l3
  have slotN : (p.slot.val w3).toNat = slot := by rw [h3.slotV, ofNat_toNat_lt (by omega)]
  -- the bounds
  refine Can.step (P := fun _ s' w' => s'.nextWord = s3.nextWord ∧ w' = w3) ?_ fun _ s4 w4 _ _ g4 ⟨n4, e4⟩ => ?_
  · unfold boundsW
    refine (can_small g3 pl3.amount (by decide) h3.amount).step fun _ t1 u1 _ _ k1 ⟨m1, d1⟩ => ?_
    subst d1
    refine (can_small k1 (by rw [m1]; exact pl3.balance) (by decide) h3.balance).step fun _ t2 u2 _ _ k2 ⟨m2, d2⟩ => ?_
    subst d2
    refine (can_small k2 (by rw [m2, m1]; exact pl3.queuedAt) (by decide) h3.queued).step fun _ t3 u3 _ _ k3 ⟨m3, d3⟩ => ?_
    subst d3
    refine (can_small k3 (by rw [m3, m2, m1]; exact pl3.deadline) (by decide) h3.deadline).step fun _ t4 u4 _ _ k4 ⟨m4, d4⟩ => ?_
    subst d4
    exact (can_small k4 (by rw [m4, m3, m2, m1]; exact pl3.slot) (by decide) (by rw [slotN]; exact hs)).mono fun _ _ _ _ ⟨a, b⟩ => ⟨by rw [a, m4, m3, m2, m1], b⟩
  subst e4
  rw [← n4] at pl3 i0 i1 i3
  refine (can_open g4 pl3 i0 i1 i0 pl3.before h3.before (by rw [z0, z1, h3.cell])).step fun _ s5 w5 l5 e5 g5 _ => ?_
  have pl5 := pl3.mono l5; have h5 := h3.ext e5 pl3
  have y0 := (val_ext e5 i0).trans z0; have y3 := (val_ext e5 i3).trans z3
  have i0 := Nat.lt_of_lt_of_le i0 l5; have i3 := Nat.lt_of_lt_of_le i3 l5
  have slotN : (p.slot.val w5).toNat = slot := by rw [h5.slotV, ofNat_toNat_lt (by omega)]
  -- late
  refine Can.step (P := fun _ _ _ => True) ?_ fun _ s6 w6 l6 e6 g6 _ => ?_
  · unfold beforeW
    refine (can_le g5 (opd_word pl5.slot 0) (opd_word pl5.deadline 0) (word_nat _ _) (word_nat _ _) (by omega) (by have := h5.deadline; omega)).step
      fun m s' w' _ _ g' ⟨mb, mv⟩ => (can_row g' ⟨bounded_zero _, bounded_zero _, bounded_xor mb (bounded_zero _)⟩ ?_).mono fun _ _ _ _ _ => trivial
    rw [eqLin_sat_iff, mv, decide_eq_false (by have := h5.late; omega)]; rfl
  have pl6 := pl5.mono l6; have h6 := h5.ext e6 pl5
  have y0 := (val_ext e6 i0).trans y0; have y3 := (val_ext e6 i3).trans y3
  have i0 := Nat.lt_of_lt_of_le i0 l6; have i3 := Nat.lt_of_lt_of_le i3 l6
  refine (can_eq g6 pl6.paid i0 (h6.paid.trans y0.symm)).step fun _ s7 w7 _ _ g7 ⟨n7, e7⟩ => ?_
  subst e7
  rw [← n7] at pl6 i0 i3
  have slotN : (p.slot.val w7).toNat = slot := by rw [h6.slotV, ofNat_toNat_lt (by omega)]
  have q6 := h6.queued; have lk := S.lock_lt; have rv := S.review_lt
  -- the end of the review
  obtain ⟨w8, e8, g8, iu⟩ : Can (laterW c.queuedAt p.slot S.lock S.review) s7 w7 (fun o s' _ => o.idx < s'.nextWord) := by
    unfold laterW
    refine (can_add g7 (opd_word pl6.queuedAt 0) (opd_const _ _)).step fun u t1 u1 k1 x1 f1 ⟨iu, vu⟩ => ?_
    refine (can_add f1 (opd_word (Nat.lt_of_lt_of_le pl6.slot k1) 0) (opd_const _ _)).step fun v t2 u2 k2 x2 f2 ⟨iv, vv⟩ => ?_
    have iu2 := Nat.lt_of_lt_of_le iu k2
    have sum : ∀ (z : BitVec 64) (n : Nat), z + BitVec.ofNat 64 n = BitVec.ofNat 64 (z.toNat + n) := fun z n => by
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine (can_le f2 (opd_word iu2 0) (opd_word iv 0) (x := (c.queuedAt.val w7).toNat + S.lock) (y := (p.slot.val w7).toNat + S.review)
      ?_ ?_ (by omega) (by omega)).step fun m t3 u3 k3 x3 f3 ⟨mb, mv⟩ => ?_
    · rw [Opd.val_word, val_ext x2 iu, vu, Opd.val_word, Opd.val_const]
      simp only [Fin.val_zero, BitVec.shiftLeft_zero]; exact sum _ _
    · rw [Opd.val_word, vv, Opd.val_word, Opd.val_const, val_ext x1 pl6.slot]
      simp only [Fin.val_zero, BitVec.shiftLeft_zero]; exact sum _ _
    refine (can_and f3 mb (bounded_xor (bounded_word (Nat.lt_of_lt_of_le iu2 k3)) (bounded_word (Nat.lt_of_lt_of_le iv k3)))).step
      fun d t4 u4 k4 x4 f4 ⟨id', _⟩ => ?_
    exact (can_lin f4 (bounded_xor (bounded_word (Nat.lt_of_lt_of_le iu2 (Nat.le_trans k3 k4))) (bounded_word id'))).mono fun _ _ _ _ h => h.1
  have l8 := ((laterW c.queuedAt p.slot S.lock S.review).lawful s7).next_le
  have pl8 := pl6.mono l8; have h8 := h6.ext e8 pl6
  have uv := (laterW_sound (w := w8) c.queuedAt p.slot S.lock S.review h8.queued (by rw [h8.slotV, ofNat_toNat_lt (by omega)]; exact hs) lk rv).hold s7
    ⟨g8.sat, by rw [g8.nomul]; intro r hr; cases hr⟩
  have last := can_open g8 pl8 iu (Nat.lt_of_lt_of_le i3 l8) (Nat.lt_of_lt_of_le i0 l8) pl8.after h8.after (by
    rw [(val_ext e8 i3).trans y3, (val_ext e8 i0).trans y0]
    congr 1
    rw [← h8.cell]
    have : (((laterW c.queuedAt p.slot S.lock S.review).run s7).1).val w8 = BitVec.ofNat 64 (max ((c.queuedAt.val w8).toNat + S.lock) (slot + S.review)) := by
      rw [h8.slotV, ofNat_toNat_lt (by omega)] at uv
      rw [← uv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [this]; rfl)
  exact Can.step (P := fun o s' w' => o = ((laterW c.queuedAt p.slot S.lock S.review).run s7).1 ∧ s' = ((laterW c.queuedAt p.slot S.lock S.review).run s7).2 ∧ w' = w8)
    ⟨w8, e8, g8, rfl, rfl, rfl⟩ fun o s' w' _ _ _ ⟨a, b, c⟩ => by subst a; subst b; subst c; exact last

/-! ## Completeness -/

/-- A cell that waits, with the numbers the circuits take. -/
structure Waiting (b : Cell) : Prop where
  status : b.status = 1#64
  released : b.released = 0#64
  unlockAt : b.unlockAt = 0#64
  amount : b.amount.toNat < 2 ^ 48
  balance : b.balance.toNat < 2 ^ 56
  queued : b.queuedAt.toNat < 2 ^ 62
  deadline : b.deadline.toNat < 2 ^ 62

theorem Waiting.eta {b : Cell} (h : Waiting b) : Cell.mk b.r0 b.r1 b.r2 b.r3 b.amount b.balance b.isNew b.queuedAt b.deadline 0#64 1#64 0#64 = b := by
  have h1 := h.status; have h2 := h.released; have h3 := h.unlockAt
  cases b; simp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl

/-- **Every late withdrawal has its fallback**: whatever transaction names it, the statement that takes a waiting cell past its
deadline to review satisfies the fallback circuit. -/
theorem fallback_complete (S : Setup) {st : SolanaSquared.LegStatement} {b : Cell} (wait : Waiting b) (hs : st.slot < 2 ^ 62)
    (late : b.deadline.toNat < st.slot) (before : st.before = b.digest) (after : st.after = (fallenCell S st.slot b).digest) :
    ∃ w, (fallbackCircuit S).Sat (publicOf st 0) w := by
  -- the statement's words, then the cell's
  let cw : List (BitVec 64) := [b.r0, b.r1, b.r2, b.r3, b.amount, b.balance, b.isNew, b.queuedAt, b.deadline]
  let ws := publicOf st 0 ++ cw
  let w0 : Nat → BitVec 64 := fun i => ws.getD i 0#64
  let p := (pubs.run SlabSt.empty).1
  let s0 := (pubs.run SlabSt.empty).2
  let c := (wires.run s0).1
  let s1 := (wires.run s0).2
  have fine : Fine w0 s1 := ⟨fun r (hr : r ∈ ([] : List SlabAndRow)) => (List.not_mem_nil hr).elim, fun r (hr : r ∈ ([] : List SlabAndRow)) => (List.not_mem_nil hr).elim, rfl⟩
  have tw : ∀ d : SolanaSquared.Digest, ∃ a0 a1 a2 a3 a4 a5 a6, d.toWords = [a0, a1, a2, a3, a4, a5, a6] := fun d => ⟨_, _, _, _, _, _, _, rfl⟩
  have aw : ∃ a0 a1 a2 a3, addressWords st.key = [a0, a1, a2, a3] := ⟨_, _, _, _, rfl⟩
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, ht⟩ := tw st.tx
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, hu⟩ := tw st.before
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, hv⟩ := tw st.after
  obtain ⟨a0, a1, a2, a3, ha⟩ := aw
  have hws : ws = [t0, t1, t2, t3, t4, t5, t6, u0, u1, u2, u3, u4, u5, u6, v0, v1, v2, v3, v4, v5, v6, a0, a1, a2, a3, BitVec.ofNat 64 st.slot, 0#64] ++ cw := by
    show (st.tx.toWords ++ (st.before.toWords ++ (st.after.toWords ++ (addressWords st.key ++ _)))) ++ cw = _
    rw [ht, hu, hv, ha]; rfl
  have rd : ∀ i, w0 i = ([t0, t1, t2, t3, t4, t5, t6, u0, u1, u2, u3, u4, u5, u6, v0, v1, v2, v3, v4, v5, v6, a0, a1, a2, a3, BitVec.ofNat 64 st.slot, 0#64] ++ cw).getD i 0#64 :=
    fun i => by show ws.getD i 0#64 = _; rw [hws]
  have hcell : c.cell w0 0#64 1#64 0#64 = b := by
    show Cell.mk (w0 27) (w0 28) (w0 29) (w0 30) (w0 31) (w0 32) (w0 33) (w0 34) (w0 35) 0#64 1#64 0#64 = b
    simp only [rd]
    exact wait.eta
  have hamount : c.amount.val w0 = b.amount := by have h := congrArg Cell.amount hcell; exact h
  have hbalance : c.balance.val w0 = b.balance := by have h := congrArg Cell.balance hcell; exact h
  have hqueued : c.queuedAt.val w0 = b.queuedAt := by have h := congrArg Cell.queuedAt hcell; exact h
  have hdeadline : c.deadline.val w0 = b.deadline := by have h := congrArg Cell.deadline hcell; exact h
  have L : Late S w0 p c st.slot b := {
    cell := hcell
    slotV := rd 25
    paid := rd 26
    before := by
      rw [← before, hu]
      show [w0 7, w0 8, w0 9, w0 10, w0 11, w0 12, w0 13] = _
      simp only [rd]; rfl
    after := by
      rw [← after, hv]
      show [w0 14, w0 15, w0 16, w0 17, w0 18, w0 19, w0 20] = _
      simp only [rd]; rfl
    amount := by rw [hamount]; exact wait.amount
    balance := by rw [hbalance]; exact wait.balance
    queued := by rw [hqueued]; exact wait.queued
    deadline := by rw [hdeadline]; exact wait.deadline
    slot_lt := hs
    late := by rw [hdeadline]; exact late }
  have P : Placed p c s1.nextWord := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  obtain ⟨w', ex, g, -⟩ := can_fallback S fine P L
  refine ⟨w', (sat_iff_pubIo _ _ w').2 ⟨?_, ?_⟩⟩
  · have e1 : (SlabM.build (circuitOf (fallbackW S))).pubIoWords = List.range 27 := by
      show ((fallbackW S p c).run s1).2.pubIoRev.reverse = _
      rw [fallbackW_pub]; rfl
    show publicOf st 0 = (SlabM.build (circuitOf (fallbackW S))).pubIoWords.map w'
    rw [e1]
    have e2 : (List.range 27).map w' = (List.range 27).map w0 := List.map_congr_left fun i hi => ex i (by
      have := List.mem_range.mp hi; show i < 36; omega)
    rw [e2]
    have e3 : ws = publicOf st 0 ++ cw := rfl
    have l27 : (publicOf st 0).length = 27 := by simp [publicOf, addressWords_length]
    apply List.ext_getElem
    · rw [l27]; simp
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_range]
      show _ = (publicOf st 0 ++ cw).getD i 0#64
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, List.getElem?_eq_getElem h1]; rfl
  · obtain ⟨a, m⟩ := (toCircuit_rows_iff w' ((circuitOf (fallbackW S)).run SlabSt.empty).2).2
      ⟨g.sat, by
        show ∀ r ∈ ((fallbackW S p c).run s1).2.mulRowsRev, r.Sat w'
        rw [g.nomul]; intro r hr; cases hr⟩
    exact ⟨a, m, fun rd h => by cases h⟩

/-! ## The payee -/

theorem le8_inj {x y : BitVec 64} (h : le8 x = le8 y) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb : byteOf x (i / 8) = byteOf y (i / 8) := by
    have := congrArg (fun l => byteAt l (i / 8)) h
    rwa [byteAt_le8 _ _ (by omega), byteAt_le8 _ _ (by omega)] at this
  have := congrArg (fun b : UInt8 => b.toNat.testBit (i % 8)) hb
  rwa [byteOf_bit _ _ _ (by omega), byteOf_bit _ _ _ (by omega), show 8 * (i / 8) + i % 8 = i by omega] at this

theorem flat_inj : ∀ {x y : List (BitVec 64)}, x.length = y.length → x.flatMap le8 = y.flatMap le8 → x = y
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: x, b :: y, h, e => by
    simp only [List.flatMap_cons] at e
    obtain ⟨e1, e2⟩ := List.append_inj e rfl
    rw [le8_inj e1, flat_inj (by simpa using h) e2]

/-- A payment message names one payee and one amount. -/
theorem payMessage_inj {p p' g g' r r' l l' : List (BitVec 64)} {a a' : Nat} (hp : p.length = 4) (hp' : p'.length = 4) (hg : g.length = 4) (hg' : g'.length = 4)
    (hr : r.length = 4) (hr' : r'.length = 4) (hl : l.length = 4) (hl' : l'.length = 4) (h : payMessage p g r l a = payMessage p' g' r' l' a') :
    g = g' ∧ r = r' ∧ BitVec.ofNat 64 a = BitVec.ofNat 64 a' := by
  unfold payMessage at h
  have len : ∀ (x y z : List (BitVec 64)) (u : List (BitVec 64)), x.length = 4 → y.length = 4 → z.length = 4 → u.length = 4 →
      (x ++ (y ++ (z ++ (List.replicate 4 0#64 ++ u)))).length = 20 := fun x y z u a b c d => by simp [a, b, c, d]
  obtain ⟨h1, h2⟩ := List.append_inj h (by
    rw [List.length_append, List.length_append, flatMap_le8_length, flatMap_le8_length, len _ _ _ _ hp hg hr hl, len _ _ _ _ hp' hg' hr' hl'])
  obtain ⟨-, h1⟩ := List.append_inj h1 rfl
  have h1 := flat_inj ((len p g r l hp hg hr hl).trans (len p' g' r' l' hp' hg' hr' hl').symm) h1
  obtain ⟨-, h1⟩ := List.append_inj h1 (hp.trans hp'.symm)
  obtain ⟨h0, h1⟩ := List.append_inj h1 (hg.trans hg'.symm)
  obtain ⟨h1, -⟩ := List.append_inj h1 (hr.trans hr'.symm)
  obtain ⟨-, h2⟩ := List.append_inj h2 rfl
  exact ⟨h0, h1, le8_inj h2⟩

/-- **A substituted payee needs a collision.** If a gate leg pays and its transaction is the message that sends lamports from the gate
to `thief`, then `thief` is the recipient of the gate's withdrawal and the amount is the withdrawal's; or two different
messages have the transaction's digest. -/
theorem substituted_payee {S : Setup} {st : SolanaSquared.LegStatement} (mv : InferenceActionGate.GateMove (cellGate S) st)
    (pays : PanZk.Bushel.DeltaVec.net st.deltas SolanaSquared.native ≠ 0) {payer gate thief life : List (BitVec 64)} {a : Nat} (hp : payer.length = 4) (hg : gate.length = 4)
    (ht : thief.length = 4) (hl : life.length = 4) (tx : st.tx = txDigest (payMessage payer gate thief life a)) :
    (∃ gs id, (cellGate S).commit gs = st.before ∧ PanZk.Bushel.DeltaVec.net st.deltas SolanaSquared.native = -((gs.action id).amount : Int) ∧
      thief = limbs 4 (gs.action id).recipient ∧ BitVec.ofNat 64 a = BitVec.ofNat 64 (gs.action id).amount) ∨
    ∃ m m' : List UInt8, m ≠ m' ∧ txDigest m = st.tx ∧ txDigest m' = st.tx := by
  obtain ⟨gs, gt, bal, paid, h1, -, -, -, -, hd, -, pay⟩ := mv
  have hd : PanZk.Bushel.DeltaVec.net st.deltas SolanaSquared.native = -(paid : Int) := hd
  obtain ⟨id, -, -, amount, payer', life', hp', hl', tx'⟩ := pay (by intro e; rw [e] at hd; exact pays hd)
  by_cases e : payMessage payer gate thief life a = payMessage payer' (addressWords st.key) (limbs 4 (gs.action id).recipient) life' paid
  · obtain ⟨-, e1, e2⟩ := payMessage_inj hp hp' hg (addressWords_length _) ht rfl hl hl' e
    exact .inl ⟨gs, id, h1, by rw [hd, amount], e1, by rw [e2, amount]⟩
  · exact .inr ⟨_, _, e, tx.symm, tx'.symm⟩

/-! ## The gate in the kernel -/

open PanZk.Zkvm.SolanaSquared (Backend L2State Config Action Exec Evidence VkAccount Account Leg get put apply net solvent LegStatement)
open PanZk.Zkvm.InferenceActionGate (GateKey gearA_release fallback_accepted fallbackLeg)

/-- A statement satisfies one of the key's three circuits. -/
def Satisfied (S : Setup) (st : LegStatement) (paid : Nat) : Prop :=
  (∃ w, (settleCircuit S).Sat (publicOf st paid) w) ∨ (∃ w, (fallbackCircuit S).Sat (publicOf st paid) w) ∨ ∃ w, releaseCircuit.Sat (publicOf st paid) w

/-- Under the key `vk` an accepted proof has a witness of one of the three circuits on the statement's public words. It is asked of
the proofs that an action shows (`Backend.shown`), and of no others: of every proof there could be it is false of any succinct system. -/
def GateProofs {P : Type} (be : Backend P) (S : Setup) (vk : SolanaSquared.Digest) : Prop :=
  ∀ st p, be.leg vk st p = true → ∃ paid, Shape st paid ∧ Satisfied S st paid

/-- Whoever has a witness of the fallback's circuit can prove it under the key `vk`. -/
def FallbackProves {P : Type} (be : Backend P) (S : Setup) (vk : SolanaSquared.Digest) : Prop :=
  ∀ st, Shape st 0 → (∃ w, (fallbackCircuit S).Sat (publicOf st 0) w) → ∃ p, be.leg vk st p = true

/-- The key's proofs are moves of the gate. -/
theorem gate_key {P : Type} {be : Backend P} {S : Setup} {vk : SolanaSquared.Digest} (h : GateProofs be S vk) : GateKey be (cellGate S) vk := by
  intro st p ok
  obtain ⟨paid, shape, sat⟩ := h st p ok
  rcases sat with ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨w, hw⟩
  · exact settle_sound S shape hw
  · exact fallback_sound S shape hw
  · exact release_sound S shape hw

open PanZk.Zkvm.SolanaSquared (Key Digest Ledger Balances native write writable writeAll write_held putAll get_putAll get_put
  clear_some exec_clears legAllCfg_other legAllCfg_each legAllCfg_vk legAllCfg_port legFlow heldBy ofDeltas creditTo creditTo_holds)

/-- The ledger key encoded in the four recipient words of a transfer. -/
def recipientKey (r : List (BitVec 64)) : Key := BitVec.ofNat 400 (number r)

/-- An account's lamports after `n` more came. An address with no account gets one, of the System program and
without data, whose digest is `empty`. -/
def creditLamports (empty : Digest) (n : Nat) : Option Account → Option Account
  | none => some (.svm n none empty)
  | some a => creditTo native n a

theorem creditLamports_holds {empty : Digest} {n : Nat} {was : Option Account} {new : Account} (h : creditLamports empty n was = some new) :
    net new.holds native = net (heldBy was) native + (n : Int) := by
  cases was with
  | none =>
    simp only [creditLamports, Option.some.injEq] at h
    subst h
    simp [Account.holds, heldBy, net]
  | some a =>
    have := creditTo_holds h native
    rw [ite_eq_left rfl] at this
    exact this

/-- **The message ran**: it is a transfer from the account at `k`, and its recipient has the amount by a write, over what the
address had or over nothing, or by the legs of a key's account. -/
def TransferRuns {P : Type} (empty : Digest) (s : L2State) (e : Exec P) (k : Key) (msg : List UInt8) : Prop :=
  ∃ (payer r life : List (BitVec 64)) (amount : BitVec 64),
    payer.length = 4 ∧ r.length = 4 ∧ life.length = 4 ∧ msg = payMessage payer (addressWords k) r life amount.toNat ∧ e.tx = txDigest msg ∧
    ((recipientKey r ∉ e.legs.map (·.key) ∧ (e.writes.map (·.1)).Nodup ∧
        ∃ new, creditLamports empty amount.toNat (get (recipientKey r) s.accounts) = some new ∧ (recipientKey r, new) ∈ e.writes) ∨
      (recipientKey r ∈ e.legs.map (·.key) ∧ net (legFlow (recipientKey r) e.legs) native = (amount.toNat : Int)))

/-! ### What the verifier replays

`evidence::rerun` takes the message with the digest of the statement, carries it out on the accounts before (`walk_images`) and compares: the
accounts after, and for each account of a leg the lamports that its legs move. `replayed` is what that says of a gate's transfer: its two
accounts, whatever else the statement has. -/

/-- The lamports that the legs of the account at `j` move into it. -/
def called (st : SolanaSquared.SvmStatement) (j : Key) : Int :=
  net ((st.calls.filter fun c => c.1 == j).flatMap fun c => ofDeltas c.2.2) native

def replayed (empty : Digest) (k : Key) (r : List (BitVec 64)) (amount : Nat) (st : SolanaSquared.SvmStatement) : Bool :=
  decide ((st.after.map (·.1)).Nodup ∧ called st k = -(amount : Int)) &&
  if recipientKey r ∈ st.calls.map (·.1) then decide (called st (recipientKey r) = (amount : Int))
  else ((st.before.find? fun w => w.1 == recipientKey r).bind fun w => creditLamports empty amount w.2).any fun new =>
    decide ((recipientKey r, new) ∈ st.after)

/-- `SolanaSquared bridge program v1.`: a transfer there is an exit. -/
def bridgeKey : Key := 0x2e3176206d6172676f7270206567646972622064657261757153616e616c6f53#400

/-- The evidence for writes was accepted, as steps of the built-in programs or as runs. -/
def Accepted {P : Type} (be : Backend P) (st : SolanaSquared.SvmStatement) (p : P) : Prop := be.builtin st p = true ∨ be.bytecode st p = true

/-- **The verifier of writes replays messages** (`SolanaProof::verify`, for both kinds of evidence): `message p` is the message that the proof carries.
It has the statement's digest; and when it is a gate's transfer, the statement is of what the transfer does. -/
structure Replays {P : Type} (be : Backend P) (empty : Digest) (message : P → List UInt8) : Prop where
  digest : ∀ {st p}, Accepted be st p → st.tx = txDigest (message p)
  transfer : ∀ {st p} {payer r life : List (BitVec 64)} {k : Key} {amount : BitVec 64}, Accepted be st p →
    message p = payMessage payer (addressWords k) r life amount.toNat → payer.length = 4 → r.length = 4 → life.length = 4 →
    recipientKey (addressWords k) = k → recipientKey r ≠ bridgeKey → 0 < amount.toNat → replayed empty k r amount.toNat st = true
  /-- The kernel's ledger has no queue of ordered messages. -/
  ordered : ∀ st p, be.ordered st p = false

theorem called_legs {P : Type} (s : L2State) (e : Exec P) (j : Key) :
    called (SolanaSquared.statementOf s e) j = net (legFlow j e.legs) native := by
  unfold called legFlow SolanaSquared.statementOf
  rw [List.filter_map, List.flatMap_map]
  rfl

/-- A replayed statement of an execution is of a transfer that ran in it. -/
theorem TransferRuns.of_replayed {P : Type} {empty : Digest} {s : L2State} {e : Exec P} {k : Key} {payer r life : List (BitVec 64)} {amount : BitVec 64}
    (hp : payer.length = 4) (hr : r.length = 4) (hl : life.length = 4) (tx : e.tx = txDigest (payMessage payer (addressWords k) r life amount.toNat))
    (ok : replayed empty k r amount.toNat (SolanaSquared.statementOf s e) = true) :
    TransferRuns empty s e k (payMessage payer (addressWords k) r life amount.toNat) := by
  unfold replayed at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨both, ok⟩ := ok
  have distinct := (of_decide_eq_true both).1
  have keys : (SolanaSquared.statementOf s e).calls.map (·.1) = e.legs.map (·.key) := by
    simp only [SolanaSquared.statementOf, List.map_map, Function.comp_def]
  rw [keys] at ok
  refine ⟨payer, r, life, amount, hp, hr, hl, rfl, tx, ?_⟩
  split at ok
  · next m => exact .inr ⟨m, (called_legs s e _).symm.trans (of_decide_eq_true ok)⟩
  · next m =>
    refine .inl ⟨m, distinct, ?_⟩
    cases bound : (((SolanaSquared.statementOf s e).before.find? fun w => w.1 == recipientKey r).bind fun w => creditLamports empty amount.toNat w.2) with
    | none => rw [bound] at ok; cases ok
    | some new =>
      rw [bound] at ok
      obtain ⟨w, found, credit⟩ := Option.bind_eq_some_iff.1 bound
      have key : w.1 = recipientKey r := by simpa using List.find?_some found
      obtain ⟨a, _, eq⟩ := List.mem_map.1 (List.mem_of_find?_eq_some found)
      obtain ⟨e1, e2⟩ := Prod.mk.inj eq
      have was : w.2 = get (recipientKey r) s.accounts := by rw [← key, ← e1]; exact e2.symm
      exact ⟨new, was ▸ credit, of_decide_eq_true ok⟩

private theorem written_ledger {cfg : Config} :
    ∀ (ws : List (Key × Account)) {l l' : Ledger} {b : Balances},
    writeAll cfg l ws = some (l', b) → l' = putAll l ws
  | [], l, _, _, h => by
    simp only [writeAll, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  | (k, a) :: ws, l, _, _, h => by
    simp only [writeAll] at h
    split at h
    · cases h
    rename_i l₁ y one
    split at h
    · cases h
    rename_i l₂ z more
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [written_ledger ws more, (write_held one native).2]
    rfl

/-- No write makes a key's account: one that is there after the writes was there before. -/
private theorem unwritten_vk {cfg : Config} {k : Key} {v : VkAccount} :
    ∀ (ws : List (Key × Account)) {l l' : Ledger} {b : Balances},
    writeAll cfg l ws = some (l', b) → get k l' = some (.vk v) → get k l = some (.vk v)
  | [], l, _, _, h, g => by
    simp only [writeAll, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ g
  | (j, a) :: ws, l, _, _, h, g => by
    simp only [writeAll] at h
    split at h
    · cases h
    rename_i l₁ y one
    split at h
    · cases h
    rename_i l₂ z more
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have g := unwritten_vk ws more g
    rw [(write_held one native).2, get_put] at g
    split at g
    · obtain rfl := Option.some.inj g
      simp [write, writable] at one
    · exact g

/-- A leg is of a key's account, which was there before the action. -/
private theorem leg_was_vk {P : Type} {be : Backend P} {cfg : Config} {s s' : L2State} {e : Exec P} (h : apply cfg be s (.exec e) = some s')
    {j : Key} (m : j ∈ e.legs.map (·.key)) : ∃ v, get j s.accounts = some (.vk v) := by
  obtain ⟨-, -, l, _, l', ew, el, -, -, -⟩ := clear_some (exec_clears h).2
  obtain ⟨g, mem, rfl⟩ := List.mem_map.1 m
  obtain ⟨v, -, there, -⟩ := legAllCfg_each _ el g mem
  exact ⟨v, unwritten_vk _ ew there⟩

/-- The recipient and the amount are those of the bytes, and nothing later in the action takes the credit back. -/
theorem transfer_credit {P : Type} {be : Backend P} {cfg : Config} {s s' : L2State} {e : Exec P}
    (h : apply cfg be s (.exec e) = some s') {empty : Digest} {k : Key} {p r life : List (BitVec 64)} {amount : Nat}
    (hp : p.length = 4) (hr : r.length = 4) (hl : life.length = 4) (bound : amount < 2 ^ 64)
    (run : TransferRuns empty s e k (payMessage p (addressWords k) r life amount)) :
    net (heldBy (get (recipientKey r) s'.accounts)) native = net (heldBy (get (recipientKey r) s.accounts)) native + (amount : Int) := by
  obtain ⟨p', r', life', n, hp', hr', hl', eq, -, how⟩ := run
  obtain ⟨-, rfl, hn⟩ := payMessage_inj hp hp' (addressWords_length _) (addressWords_length _) hr hr' hl hl' eq
  have amount_eq : amount = n.toNat := by
    have := congrArg BitVec.toNat hn
    simp only [BitVec.toNat_ofNat] at this
    omega
  subst amount_eq
  obtain ⟨-, -, l, written, l', ew, el, -, -, rfl⟩ := clear_some (exec_clears h).2
  show net (heldBy (get _ l')) native = _
  rcases how with ⟨away, distinct, new, credit, mem⟩ | ⟨mem, flow⟩
  · rw [legAllCfg_other _ el away, written_ledger _ ew, get_putAll _ _ distinct mem, ← creditLamports_holds credit]
    rfl
  · obtain ⟨g, m, key⟩ := List.mem_map.1 mem
    obtain ⟨v, -, there, -⟩ := legAllCfg_each _ el g m
    rw [key] at there
    obtain ⟨w, after, -⟩ := legAllCfg_vk _ el there
    rw [after, unwritten_vk _ ew there, ← flow]
    exact legAllCfg_port _ el there after native

/-- The message that the evidence of an action carries, where it carries one. -/
def shownMessage {P : Type} (message : P → List UInt8) : Evidence P → List UInt8
  | .builtin p | .bytecode p | .ordered p => message p

/-- **A transaction that pays pays.** `m` is the message that came with the action, of which the ledger read the accounts it names. If the action is accepted and
its digest is that of a payment to an address where no key's account is, the address has the amount more afterwards, whether or not it had an account; or `m`, or the message in the
evidence, is another message with that digest. That something ran is no premise: the recipient is named, so it was written, so the verifier replayed a message. -/
theorem payment_lands {P : Type} {be : Backend P} {cfg : Config} {message : P → List UInt8} (replays : Replays be cfg.empty message)
    {s s' : L2State} {e : Exec P} (h : apply cfg be s (.exec e) = some s') {k : Key} (address : recipientKey (addressWords k) = k) {recipient amount : Nat}
    (payment : Pays k e.tx recipient amount) (pos : 0 < amount) (bound : amount < 2 ^ 64)
    (inside : recipientKey (limbs 4 recipient) ≠ bridgeKey) (ordinary : ∀ v, get (recipientKey (limbs 4 recipient)) s.accounts ≠ some (.vk v))
    {m : List UInt8} (came : e.tx = txDigest m)
    (names : ∀ payer life, m = payMessage payer (addressWords k) (limbs 4 recipient) life amount →
      ∃ ks, cfg.names e.tx = some ks ∧ recipientKey (limbs 4 recipient) ∈ ks) :
    net (heldBy (get (recipientKey (limbs 4 recipient)) s'.accounts)) native =
        net (heldBy (get (recipientKey (limbs 4 recipient)) s.accounts)) native + (amount : Int) ∨
      ∃ payer life : List (BitVec 64), payer.length = 4 ∧ life.length = 4 ∧
        let paid := payMessage payer (addressWords k) (limbs 4 recipient) life amount
        e.tx = txDigest paid ∧ ∃ other, (other = m ∨ other = shownMessage message e.evidence) ∧ other ≠ paid ∧ e.tx = txDigest other := by
  obtain ⟨payer, life, hp, hl, tx⟩ := payment
  by_cases same : m = payMessage payer (addressWords k) (limbs 4 recipient) life amount
  case neg => exact .inr ⟨payer, life, hp, hl, tx, m, .inl rfl, same, came⟩
  obtain ⟨ks, named, mem⟩ := names payer life same
  have away : recipientKey (limbs 4 recipient) ∉ e.legs.map (·.key) := fun m => by
    obtain ⟨v, there⟩ := leg_was_vk h m
    exact ordinary v there
  have does := (exec_clears h).1
  unfold Exec.does at does
  rw [Bool.and_eq_true, named] at does
  have touched := List.contains_iff_mem.1 (List.all_eq_true.1 does.2 _ mem)
  have wrote : e.writes ≠ [] := fun none => by
    rcases List.mem_append.1 touched with t | t
    · rw [none] at t; cases t
    · exact away t
  have ok := (clear_some (exec_clears h).2).2.1.resolve_left wrote
  have shown : ∃ p, Accepted be (SolanaSquared.statementOf s e) p ∧ shownMessage message e.evidence = message p := by
    cases ev : e.evidence with
    | builtin p => rw [ev] at ok; exact ⟨p, .inl ok, rfl⟩
    | bytecode p => rw [ev] at ok; exact ⟨p, .inr ok, rfl⟩
    | ordered p =>
      rw [ev] at ok
      have no := replays.ordered (SolanaSquared.statementOf s e) p
      have yes : be.ordered (SolanaSquared.statementOf s e) p = true := ok
      rw [no] at yes; cases yes
  obtain ⟨p, accepted, is⟩ := shown
  have digest : e.tx = txDigest (message p) := replays.digest accepted
  by_cases carried : message p = payMessage payer (addressWords k) (limbs 4 recipient) life amount
  case neg => exact .inr ⟨payer, life, hp, hl, tx, _, .inr rfl, by rw [is]; exact carried, by rw [is]; exact digest⟩
  have word : (BitVec.ofNat 64 amount).toNat = amount := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt bound
  have ran := replays.transfer (amount := BitVec.ofNat 64 amount) accepted (by rw [word]; exact carried) hp rfl hl address inside (by rw [word]; exact pos)
  have runs := TransferRuns.of_replayed hp rfl hl (by rw [word]; exact tx) ran
  rw [word] at runs
  exact .inl (transfer_credit h hp rfl hl bound runs)

/-- Compare any executed message with the withdrawal's payment. If the balance fails
to rise, there are two different messages with this very transaction digest. -/
theorem transfer_credit_or_collision {P : Type} {be : Backend P} {cfg : Config} {s s' : L2State} {e : Exec P}
    (h : apply cfg be s (.exec e) = some s') {empty : Digest} {k : Key} {recipient amount : Nat}
    (payment : Pays k e.tx recipient amount) (bound : amount < 2 ^ 64)
    {actual : List UInt8} (run : TransferRuns empty s e k actual) :
    let r := limbs 4 recipient
    net (heldBy (get (recipientKey r) s'.accounts)) native = net (heldBy (get (recipientKey r) s.accounts)) native + (amount : Int) ∨
    (∃ payer life : List (BitVec 64), payer.length = 4 ∧ life.length = 4 ∧
      let msg := payMessage payer (addressWords k) r life amount
      actual ≠ msg ∧ e.tx = txDigest actual ∧ e.tx = txDigest msg) := by
  obtain ⟨payer, life, hp, hl, tx⟩ := payment
  by_cases same : actual = payMessage payer (addressWords k) (limbs 4 recipient) life amount
  · subst actual
    exact .inl (transfer_credit h hp rfl hl bound run)
  · obtain ⟨_, _, _, _, _, _, _, _, digest, _⟩ := run
    exact .inr ⟨payer, life, hp, hl, same, digest, tx⟩

/-! ### A verifier that replays -/

/-- A payment, opened. -/
structure GatePayment where
  payer : Key
  gate : Key
  payee : Key
  lifetime : BitVec 256
  amount : BitVec 64

def GatePayment.message (t : GatePayment) : List UInt8 :=
  payMessage (addressWords t.payer) (addressWords t.gate) (addressWords t.payee) (limbs 4 t.lifetime.toNat) t.amount.toNat

/-- The verifier that takes payments of gates and nothing else for writes, and replays each. -/
def payBackend (be : Backend Unit) (empty : Digest) : Backend GatePayment where
  builtin st t := decide (recipientKey (addressWords t.gate) = t.gate ∧ st.tx = txDigest t.message) && replayed empty t.gate (addressWords t.payee) t.amount.toNat st
  bytecode _ _ := false
  leg vk st _ := be.leg vk st ()
  handover vk tx k n next _ := be.handover vk tx k n next ()
  floor f vk _ := be.floor f vk ()

theorem payBackend_builtin {be : Backend Unit} {empty : Digest} {st : SolanaSquared.SvmStatement} {t : GatePayment}
    (canon : recipientKey (addressWords t.gate) = t.gate) (tx : st.tx = txDigest t.message) :
    (payBackend be empty).builtin st t = replayed empty t.gate (addressWords t.payee) t.amount.toNat st := by
  show (decide (_ ∧ _) && _) = _
  rw [decide_eq_true ⟨canon, tx⟩, Bool.true_and]

/-- There are such verifiers. -/
theorem payBackend_replays (be : Backend Unit) (empty : Digest) : Replays (payBackend be empty) empty GatePayment.message := by
  have accepted : ∀ {st t}, Accepted (payBackend be empty) st t → (recipientKey (addressWords t.gate) = t.gate ∧ st.tx = txDigest t.message) ∧
      replayed empty t.gate (addressWords t.payee) t.amount.toNat st = true := by
    rintro st t (ok | ok)
    · simp only [payBackend, Bool.and_eq_true, decide_eq_true_eq] at ok; exact ok
    · cases ok
  refine ⟨fun a => (accepted a).1.2, ?_, fun _ _ => rfl⟩
  intro st t payer r life k amount a is hp hr hl address _ _
  obtain ⟨⟨canon, _⟩, ran⟩ := accepted a
  obtain ⟨gate, rfl, n⟩ := payMessage_inj (addressWords_length _) hp (addressWords_length _) (addressWords_length _) (addressWords_length _) hr rfl hl is
  have gate : t.gate = k := by rw [← canon, gate, address]
  have n : t.amount = amount := by simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using n
  rw [← gate, ← n]; exact ran

/-- The payment names the recipient encoded on the wire. The address
has four words even though the kernel key type is wider. -/
theorem GatePayment.pays (t : GatePayment) :
    Pays t.gate (txDigest t.message) (number (addressWords t.payee)) t.amount.toNat := by
  refine ⟨addressWords t.payer, limbs 4 t.lifetime.toNat, rfl, rfl, ?_⟩
  have addr : limbs 4 (number (addressWords t.payee)) = addressWords t.payee :=
    limbs_number (addressWords t.payee)
  rw [addr]
  rfl

/-- The very digest accepted by the replay verifier satisfies the
withdrawal gate's payment predicate for its decoded recipient. -/
theorem payBackend_pays {be : Backend Unit} {empty : Digest} {st : SolanaSquared.SvmStatement}
    {t : GatePayment} (h : Accepted (payBackend be empty) st t) :
    Pays t.gate st.tx (number (addressWords t.payee)) t.amount.toNat := by
  rw [(payBackend_replays be empty).digest h]
  exact t.pays

/-- Keeping the message and its digest but neither writing nor moving anything is no run of it. -/
#tooth tooth_transfer_without_writes :
    ∀ (P : Type) (empty : Digest) (s : L2State) (e : Exec P) (k : Key) (msg : List UInt8),
    ¬ TransferRuns empty s { e with writes := [], legs := [] } k msg := by
  rintro P empty s e k msg ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, _, _, m⟩ | ⟨m, _⟩⟩ <;> exact List.not_mem_nil m

section NewAddress
set_option exponentiation.threshold 512
open PanZk.Zkvm.SolanaSquared.Example

/-- The pool pays twenty to an address with no account. -/
private def toNew : GatePayment := ⟨payer, pool, 77#400, 0#256, 20#64⟩

/-- The action of it that writes `n` at `k`. The payer pays the fee. -/
private def pays (tx : Digest) (k : Key) (n : Nat) : Exec GatePayment :=
  ⟨tx, [(payer, .svm 995 none 0#400), (k, .svm n none 0#400)], .builtin toNew, [⟨pool, 1#400, [⟨native, -20#64⟩], toNew, 0⟩], [], 5⟩

private def naming : Config := { SolanaSquared.Example.cfg with names := fun _ => some [payer, pool, 77#400] }

private theorem pays_replayed (tx : Digest) : ([(77#400, 20), (77#400, 19), (78#400, 20)] : List (Key × Nat)).map
    (fun x => replayed 0#400 pool (addressWords 77#400) 20 (SolanaSquared.statementOf start (pays tx x.1 x.2))) = [true, false, false] := by rfl

private theorem pays_runs (tx : Digest) : (apply naming { payBackend SolanaSquared.Example.be 0#400 with builtin := fun _ _ => true } start (.exec (pays tx 77#400 20))).map
    (fun s => (get 77#400 s.accounts, (get pool s.accounts).map fun a => net a.holds native)) = some (some (.svm 20 none 0#400), some 280) := by rfl

private theorem pays_checked {tx : Digest} (is : tx = txDigest toNew.message) (k : Key) (n : Nat) :
    (payBackend SolanaSquared.Example.be 0#400).builtin (SolanaSquared.statementOf start (pays tx k n)) toNew =
      replayed 0#400 pool (addressWords 77#400) 20 (SolanaSquared.statementOf start (pays tx k n)) :=
  payBackend_builtin (t := toNew) (show recipientKey (addressWords pool) = pool by kernel_decide) is

private theorem pays_new {tx : Digest} (is : tx = txDigest toNew.message) :
    (apply naming (payBackend SolanaSquared.Example.be 0#400) start (.exec (pays tx 77#400 20))).map
        (fun s => (get 77#400 s.accounts, (get pool s.accounts).map fun a => net a.holds native)) = some (some (.svm 20 none 0#400), some 280) ∧
      (payBackend SolanaSquared.Example.be 0#400).builtin (SolanaSquared.statementOf start (pays tx 77#400 19)) toNew = false ∧
      (payBackend SolanaSquared.Example.be 0#400).builtin (SolanaSquared.statementOf start (pays tx 78#400 20)) toNew = false := by
  have each := pays_replayed tx
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at each
  refine ⟨?_, (pays_checked is _ _).trans each.2.1, (pays_checked is _ _).trans each.2.2⟩
  have good := (pays_checked is 77#400 20).trans each.1
  refine Eq.trans (congrArg _ ?_) (pays_runs tx)
  show SolanaSquared.exec _ _ _ _ = SolanaSquared.exec _ _ _ _
  unfold SolanaSquared.exec SolanaSquared.clear
  have ev : SolanaSquared.evidenceOk (payBackend SolanaSquared.Example.be 0#400) (SolanaSquared.statementOf start (pays tx 77#400 20)) (pays tx 77#400 20).evidence = true := good
  have ev' : SolanaSquared.evidenceOk { payBackend SolanaSquared.Example.be 0#400 with builtin := fun _ _ => true } (SolanaSquared.statementOf start (pays tx 77#400 20))
      (pays tx 77#400 20).evidence = true := rfl
  rw [ev, ev']
  simp only [InferenceActionGate.legAllCfg_congr (be := payBackend SolanaSquared.Example.be 0#400) (be' := { payBackend SolanaSquared.Example.be 0#400 with builtin := fun _ _ => true }) rfl]

/-- The verifier takes the payment to an address with no account, and the kernel makes the account with the twenty. The verifier
does not take nineteen written there, nor the twenty written to somebody else. -/
#tooth tooth_transfer_to_a_new_address :
    ∀ tx : Digest, tx = txDigest toNew.message →
    let v := payBackend SolanaSquared.Example.be 0#400
    get 77#400 start.accounts = none ∧
    (apply naming v start (.exec (pays tx 77#400 20))).map (fun s => (get 77#400 s.accounts, (get pool s.accounts).map fun a => net a.holds native)) =
      some (some (.svm 20 none 0#400), some 280) ∧
    v.builtin (SolanaSquared.statementOf start (pays tx 77#400 19)) toNew = false ∧
    v.builtin (SolanaSquared.statementOf start (pays tx 78#400 20)) toNew = false :=
  fun _ is => ⟨rfl, pays_new is⟩

theorem payment_to_new_address : Pays pool (txDigest toNew.message) 77 20 := by
  have good := pays_replayed (txDigest toNew.message)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at good
  have ok := (pays_checked (tx := txDigest toNew.message) rfl 77#400 20).trans good.1
  exact payBackend_pays (be := SolanaSquared.Example.be) (empty := 0#400) (t := toNew)
    (st := SolanaSquared.statementOf start (pays (txDigest toNew.message) 77#400 20)) (.inl ok)

end NewAddress

/-- **A gate debit identifies its accepted leg and the exact transfer message.**
For a pending withdrawal the verdict was clean and in time. For every transfer execution
at this digest, the recipient gains the full debit if the digest binds its actual bytes
against payment openings of this withdrawal (`transfer_credit_or_collision`). -/
theorem gate_release {P : Type} {be : Backend P} {S : Setup} {cfg : Config} {s s' : L2State} {act : Action P} (h : apply cfg be s act = some s')
    {k : Key} {v w : VkAccount} (g : get k s.accounts = some (.vk v)) (g' : get k s'.accounts = some (.vk w)) (hb : GateProofs (be.shown cfg s act) S v.vk)
    (less : net w.port native < net v.port native) :
    ∃ e, act = .exec e ∧ ∃ (sts : List LegStatement) (st : LegStatement) (gs gt : InferenceGate.View) (id : Nat),
      InferenceActionGate.ExecutedDebit (be.shown cfg s act) e s.slot k v w native
        (InferenceActionGate.GateMove (cellGate S)) sts st ∧
      (cellGate S).commit gs = st.before ∧ (cellGate S).commit gt = st.after ∧
      (∃ bal, InferenceGate.Step S.timing s.slot bal gs gt (gs.action id).amount ∧
        InferenceActionGate.SettledByClaim (cellGate S) k s.slot gs gt) ∧
      PanZk.Bushel.DeltaVec.net st.deltas native = -((gs.action id).amount : Int) ∧
      (gs.action id).released = 0 ∧ (gt.action id).released = 1 ∧
      Shape st (gs.action id).amount ∧ Satisfied S st (gs.action id).amount ∧
      Pays k e.tx (gs.action id).recipient (gs.action id).amount ∧
      (∀ actual, TransferRuns cfg.empty s e k actual →
        let r := limbs 4 (gs.action id).recipient
        (∀ payer life : List (BitVec 64), payer.length = 4 → life.length = 4 →
          let msg := payMessage payer (addressWords k) r life (gs.action id).amount
          e.tx = txDigest msg → actual = msg) →
        net (heldBy (get (recipientKey r) s'.accounts)) native =
          net (heldBy (get (recipientKey r) s.accounts)) native + ((gs.action id).amount : Int)) ∧
      ((gs.action id).status = 1 → s.slot ≤ (gs.action id).deadline ∧ ∃ x : Withdrawal, (gs.action id).input = inputOf x ∧ verdict S.model x = 1) ∧
      ((gs.action id).status ≠ 1 → (gs.action id).unlockAt ≠ 0 ∧ (gs.action id).unlockAt ≤ s.slot) := by
  obtain ⟨e, he, sts, st, gs, gt, id, debit, c0, c1, step, hd, r0, r1, pays, pend, rest⟩ :=
    gearA_release h g g' (gate_key hb) less
  obtain ⟨x, -, -, -, -, -, ok⟩ := (debit.each st debit.member).1.checked
  obtain ⟨paid, shape, sat⟩ := hb _ x.proof ok
  have hd : PanZk.Bushel.DeltaVec.net st.deltas native = -((gs.action id).amount : Int) := hd
  have same : paid = (gs.action id).amount := by have := (deltas_net shape).1; omega
  subst paid
  refine ⟨e, he, sts, st, gs, gt, id, debit, c0, c1, step, hd, r0, r1, shape, sat, pays, ?_, fun hp => ?_, rest⟩
  · intro actual run r binds
    have exec : apply cfg be s (.exec e) = some s' := by rw [← he]; exact h
    rcases transfer_credit_or_collision exec pays (Nat.lt_trans shape.paid_lt (by decide)) run with credit | ⟨payer, life, hp, hl, ne, -, tx⟩
    · exact credit
    · exact (ne (binds payer life hp hl tx)).elim
  · obtain ⟨cls, ground, -, -, intime⟩ := pend hp
    refine ⟨intime, ?_⟩
    cases ground with
    | proof ev => obtain ⟨-, -, x, hx, -, -, hv⟩ := ev; exact ⟨x, hx, hv.symm⟩
    | bond m _ => exact False.elim m

/-- **What leaves a gate arrives.** `gate_release` with a verifier that replays (`Replays`) and the message `m` that came with the action, of which the ledger read the
accounts it names: the withdrawal's recipient, where no key's account is, has the amount more after the action, whether or not it had an account; or `m`, or the
message in the evidence, is another message with the digest of the withdrawal's payment. -/
theorem gate_release_lands {P : Type} {be : Backend P} {S : Setup} {cfg : Config} {message : P → List UInt8} (replays : Replays be cfg.empty message)
    {s s' : L2State} {act : Action P} (h : apply cfg be s act = some s') {k : Key} (address : recipientKey (addressWords k) = k)
    {v w : VkAccount} (g : get k s.accounts = some (.vk v)) (g' : get k s'.accounts = some (.vk w)) (hb : GateProofs (be.shown cfg s act) S v.vk)
    (less : net w.port native < net v.port native) :
    ∃ e, act = .exec e ∧ ∃ (st : LegStatement) (gs : InferenceGate.View) (id : Nat), (cellGate S).commit gs = st.before ∧ (gs.action id).released = 0 ∧
      PanZk.Bushel.DeltaVec.net st.deltas native = -((gs.action id).amount : Int) ∧ 0 < (gs.action id).amount ∧
      let r := limbs 4 (gs.action id).recipient
      ∀ m, e.tx = txDigest m → recipientKey r ≠ bridgeKey → (∀ u, get (recipientKey r) s.accounts ≠ some (.vk u)) →
        (∀ payer life, m = payMessage payer (addressWords k) r life (gs.action id).amount → ∃ ks, cfg.names e.tx = some ks ∧ recipientKey r ∈ ks) →
        net (heldBy (get (recipientKey r) s'.accounts)) native =
            net (heldBy (get (recipientKey r) s.accounts)) native + ((gs.action id).amount : Int) ∨
          ∃ payer life : List (BitVec 64), payer.length = 4 ∧ life.length = 4 ∧
            let paid := payMessage payer (addressWords k) r life (gs.action id).amount
            e.tx = txDigest paid ∧ ∃ other, (other = m ∨ other = shownMessage message e.evidence) ∧ other ≠ paid ∧ e.tx = txDigest other := by
  obtain ⟨e, he, sts, st, gs, gt, id, debit, c0, -, -, hd, r0, -, shape, -, pays, -⟩ := gate_release h g g' hb less
  have pos : 0 < (gs.action id).amount := by
    have neg := debit.negative
    have hd' : PanZk.Bushel.DeltaVec.net st.deltas native = -((gs.action id).amount : Int) := hd
    omega
  exact ⟨e, he, st, gs, id, c0, r0, hd, pos, fun m came inside ordinary names =>
    payment_lands replays (by rw [← he]; exact h) address pays pos (Nat.lt_trans shape.paid_lt (by decide)) inside ordinary came names⟩

/-- A configuration reserves distinct transaction names for this account alone. -/
structure FallbackNames (cfg : Config) (k : Key) (pool : List Digest) : Prop where
  unique : pool.Nodup
  names : ∀ tx ∈ pool, cfg.names tx = some [k]

open PanZk.Zkvm.SolanaSquared.Book in
/-- A naming fact for the step book alone. Distinct salts whose blocks were
asked give distinct names under its binding hypothesis. This does not establish
acceptance of gate proofs in step form. Kernel messages use `of_kernel` below. -/
theorem FallbackNames.of_book {H : Comp} {Q : Asked} {cfg : Config} (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {k : Dg} {salts : List Dg}
    (distinct : salts.Nodup) (asked : ∀ x ∈ salts, ChainIn H Q Dg.zero [x, k]) :
    FallbackNames cfg (wide k) (salts.map fun x => wide (chain H [x, k])) where
  unique := by
    unfold List.Nodup at distinct ⊢
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb ne e => ne ?_) distinct
    exact (List.cons.inj (chain_eq nb (asked a ha) (asked b hb) (wide_inj e))).1
  names := by
    intro tx m
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
    exact bc.names x [k] (asked x hx)

/-! ### Kernel messages

`evidence::message(chain, nonce, &gate, &[])` names one writable signer and
no instructions. Its lifetime is the low 24 bytes of the instance digest and
a little-endian nonce. Only the gate leg is run, so no ordinary write, fee
or signature evidence is needed. -/

/-- The 69-byte legacy message, with the gate itself in the payer position. -/
def gateMessage (chainId : Digest) (k : Key) (nonce : BitVec 64) : List UInt8 :=
  [1, 0, 0, 1] ++ (addressWords k).flatMap le8 ++ (limbs 3 chainId.toNat).flatMap le8 ++ le8 nonce ++ [0]

/-- System, the bridge (`SolanaSquared bridge program v1.`), and deployed programs
are omitted by `ledger_accounts` even with an empty list of called accounts. -/
def programKeys (deployed : List Key) : List Key :=
  0#400 :: bridgeKey :: deployed

private def readLE (bs : List UInt8) : BitVec 64 := limbOfBytes (byteAt bs) 0

private theorem readLE_word (x : BitVec 64) : readLE (le8 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [readLE, limbOfBytes_bit _ _ i hi, blockBit, Nat.mul_zero, Nat.zero_add,
    byteAt_le8 x _ (by omega), byteOf_bit _ _ _ (by omega), show 8 * (i / 8) + i % 8 = i by omega]

private def readGateKey (msg : List UInt8) : Key :=
  recipientKey [readLE ((msg.drop 4).take 8), readLE ((msg.drop 12).take 8),
    readLE ((msg.drop 20).take 8), readLE ((msg.drop 28).take 8)]

private def readNonce (msg : List UInt8) : BitVec 64 := readLE ((msg.drop 60).take 8)

/-- The decoder checks the entire encoding, including the instance and the empty
instruction list, then applies the ledger's program exclusion to the decoded key. -/
def gateAccounts (chainId : Digest) (deployed : List Key) (msg : List UInt8) : Option (List Key) :=
  let k := readGateKey msg
  if gateMessage chainId k (readNonce msg) = msg then
    some (if k ∈ programKeys deployed then [] else [k])
  else none

private theorem readNonce_message (chainId : Digest) (k : Key) (n : BitVec 64) :
    readNonce (gateMessage chainId k n) = n := readLE_word n

private theorem readKey_message (chainId : Digest) {k : Key} (n : BitVec 64)
    (address : recipientKey (addressWords k) = k) : readGateKey (gateMessage chainId k n) = k := by
  let a := addressWords k
  change recipientKey [readLE (le8 a[0]!), readLE (le8 a[1]!), readLE (le8 a[2]!), readLE (le8 a[3]!)] = k
  rw [readLE_word, readLE_word, readLE_word, readLE_word]
  exact address

theorem gateAccounts_message {chainId : Digest} {deployed : List Key} {k : Key}
    (address : recipientKey (addressWords k) = k) (n : BitVec 64) :
    gateAccounts chainId deployed (gateMessage chainId k n) =
      some (if k ∈ programKeys deployed then [] else [k]) := by
  simp only [gateAccounts, readKey_message _ _ address, readNonce_message, ite_true]

/-- The digest-indexed names table for a list of gate-only kernel messages.
As in the batch's map, the last occurrence of the digest supplies the message. -/
def gateTable (chainId : Digest) (deployed : List Key) (msgs : List (List UInt8)) (tx : Digest) : Option (List Key) :=
  (msgs.reverse.find? fun m => txDigest m == tx).bind (gateAccounts chainId deployed)

private theorem gateTable_names {chainId : Digest} {deployed : List Key} {k : Key}
    {msgs : List (List UInt8)} (all : ∀ m ∈ msgs, gateAccounts chainId deployed m = some [k])
    {m : List UInt8} (mem : m ∈ msgs) : gateTable chainId deployed msgs (txDigest m) = some [k] := by
  unfold gateTable
  cases found : msgs.reverse.find? (fun x => txDigest x == txDigest m) with
  | none => exact absurd (List.find?_eq_none.mp found m (List.mem_reverse.mpr mem)) (by simp)
  | some x => exact all x (List.mem_reverse.mp (List.mem_of_find?_eq_some found))

/-- The only collision alternative concerns two distinct messages actually listed. -/
def MessageCollision (msgs : List (List UInt8)) : Prop :=
  ∃ a ∈ msgs, ∃ b ∈ msgs, a ≠ b ∧ txDigest a = txDigest b

/-- **Distinct lifetimes reserve distinct gate transactions** in the kernel's names table,
or two different listed legacy messages have the same digest. No global binding premise. -/
theorem FallbackNames.of_kernel {chainId : Digest} {deployed : List Key} {k : Key}
    (address : recipientKey (addressWords k) = k) (ordinary : k ∉ programKeys deployed)
    {nonces : List (BitVec 64)} (distinct : nonces.Nodup) (cfg : Config) :
    let msgs := nonces.map (gateMessage chainId k)
    FallbackNames { cfg with names := gateTable chainId deployed msgs } k (msgs.map txDigest) ∨
      MessageCollision msgs := by
  intro msgs
  by_cases collision : MessageCollision msgs
  · exact .inr collision
  refine .inl ⟨?_, ?_⟩
  · unfold List.Nodup at distinct ⊢
    unfold msgs
    rw [List.pairwise_map, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb ne eq => collision ?_) distinct
    refine ⟨_, List.mem_map_of_mem ha, _, List.mem_map_of_mem hb, fun same => ne ?_, eq⟩
    simpa only [readNonce_message] using congrArg readNonce same
  · intro tx ht
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
    refine gateTable_names (fun x hx => ?_) hm
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
    rw [gateAccounts_message address, ite_eq_right ordinary]

set_option exponentiation.threshold 512 in
/-- The names table of one gate-only message reserves its digest for the gate, with nothing assumed of the hash. Where a program is
deployed at that address, the same message reserves nothing. -/
#tooth tooth_kernel_reserves_names :
    ∀ (cfg : Config) (chainId : Digest) (n : BitVec 64),
    let m := gateMessage chainId 1#400 n
    FallbackNames { cfg with names := gateTable chainId [] [m] } 1#400 [txDigest m] ∧
      ¬ FallbackNames { cfg with names := gateTable chainId [1#400] [m] } 1#400 [txDigest m] := by
  intro cfg chainId n m
  have addr : recipientKey (addressWords 1#400) = 1#400 := by kernel_decide
  have one : ∀ deployed, gateTable chainId deployed [m] (txDigest m) = some (if 1#400 ∈ programKeys deployed then [] else [1#400]) := fun deployed => by
    refine Eq.trans ?_ (gateAccounts_message (chainId := chainId) (deployed := deployed) addr n)
    simp [gateTable, m]
  refine ⟨⟨by simp, fun tx mem => ?_⟩, fun bad => ?_⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact (one []).trans (by rw [ite_eq_right (by decide)])
  · have := (one [1#400]).symm.trans (bad.names _ List.mem_cons_self)
    rw [ite_eq_left (by decide)] at this
    cases this

set_option exponentiation.threshold 512 in
/-- Deploying the same address as a program removes it from the names table,
even though the gate-only message still decodes and has the same bytes. -/
#tooth tooth_fallback_program_key :
    ∀ (chainId : Digest) (n : BitVec 64),
    let msg := gateMessage chainId 1#400 n
    msg.length = 69 ∧ gateAccounts chainId [] msg = some [1#400] ∧
      gateAccounts chainId [1#400] msg = some [] := by
  intro chainId n msg
  have addr : recipientKey (addressWords 1#400) = 1#400 := by kernel_decide
  refine ⟨rfl, ?_, ?_⟩
  · unfold msg; rw [gateAccounts_message addr, ite_eq_right (by decide)]
  · unfold msg; rw [gateAccounts_message addr, ite_eq_left (by decide)]

/-- A message for the wrong instance fails the lifetime check, even when
the key and the final eight bytes of the lifetime are unchanged. -/
#tooth tooth_fallback_wrong_instance :
    let msg := gateMessage 1#400 1#400 0#64
    gateAccounts 1#400 [] msg = some [1#400] ∧ gateAccounts 0#400 [] msg = none := by
  kernel_decide

/-- Counting just the used names in the pool suffices, even when other accounts
have already executed many more transactions than there are fallback names. -/
theorem FallbackNames.fresh {cfg : Config} {k : Key} {pool : List Digest} (names : FallbackNames cfg k pool)
    {done : List Digest} (room : (done.filter fun tx => pool.contains tx).length < pool.length) :
    ∃ tx ∈ pool, tx ∉ done ∧ cfg.names tx = some [k] := by
  apply Classical.byContradiction
  intro none
  have sub : pool ⊆ done.filter (fun tx => pool.contains tx) := by
    intro tx m
    refine List.mem_filter.mpr ⟨?_, List.contains_iff_mem.mpr m⟩
    exact Classical.byContradiction fun fresh => none ⟨tx, m, fresh, names.names tx m⟩
  exact Nat.not_le_of_lt room (names.unique.length_le_of_subset sub)

/-- Duplicating a spent name would pass the capacity test using a single use, but
cannot give a fresh transaction. -/
#tooth tooth_duplicate_fallback_name :
    ∀ (cfg : Config) (k : Key) (tx : Digest),
    let pool := [tx, tx]
    ([tx].filter fun t => pool.contains t).length < pool.length ∧
      ¬ FallbackNames cfg k pool ∧ ¬ ∃ t ∈ pool, t ∉ [tx] := by
  intro cfg k tx
  refine ⟨by simp, fun n => ?_, by simp⟩
  have := n.unique
  simp at this

/-- **A waiting withdrawal past its deadline can enter review.** Within the circuit's
slot range and with room in the account's reserved names, there is a fresh transaction
and a proof. Its only leg advances the nonce, leaving balances unchanged. -/
theorem gate_fallback {P : Type} {be : Backend P} {S : Setup} {cfg : Config} {s : L2State} {k : Key} {v : VkAccount} (g : get k s.accounts = some (.vk v))
    (hb : FallbackProves be S v.vk) (funds : solvent v.port = true) (vault : solvent s.vault = true) {b : Cell} (open_ : v.commitment = b.digest) (wait : Waiting b)
    (late : b.deadline.toNat < s.slot) (hs : s.slot < 2 ^ 62) {pool : List Digest} (names : FallbackNames cfg k pool)
    (room : (s.done.filter fun tx => pool.contains tx).length < pool.length) (ev : Evidence P) :
    ∃ tx ∈ pool, tx ∉ s.done ∧ cfg.names tx = some [k] ∧
    ∃ p s', apply cfg be s (.exec ⟨tx, [], ev, [⟨k, (fallenCell S s.slot b).digest, [], p, 0⟩], [], 0⟩) = some s' ∧
      get k s'.accounts = some (.vk { v with commitment := (fallenCell S s.slot b).digest, nonce := v.nonce + 1 }) ∧
      InferenceGate.Step S.timing s.slot 0 (view S b) (view S (fallenCell S s.slot b)) 0 ∧
      (fallenCell S s.slot b).status = 3#64 ∧ s.slot + S.review ≤ (fallenCell S s.slot b).unlockAt.toNat := by
  obtain ⟨tx, m, fresh, only⟩ := names.fresh (done := s.done) room
  have fall := view_fallen S wait.queued hs wait.status wait.released
  have after : (cellGate S).commit (InferenceGate.fallen (cellGate S).timing s.slot (view S b) 1) = (fallenCell S s.slot b).digest := by
    show (cellGate S).commit (InferenceGate.fallen S.timing s.slot (view S b) 1) = _
    rw [← fall]; exact commit_view S _
  have proof : ∃ p, be.leg v.vk (fallbackLeg (cellGate S) tx k v s.slot (view S b) 1) p = true :=
    hb _ ⟨rfl, by decide, hs⟩ (fallback_complete S (b := b) wait hs late open_ after)
  obtain ⟨p, s', step, -, unlock, h1, h2⟩ := fallback_accepted g funds vault (gs := view S b) (id := 1) (by show b.status.toNat = 1; rw [wait.status]; rfl)
    (show b.deadline.toNat < s.slot from late) proof fresh only (fun _ m => List.mem_singleton.mp m) ev
  rw [after] at h1 h2
  refine ⟨tx, m, fresh, only, p, s', h1, h2, by rw [fall]; exact step, rfl, ?_⟩
  change s.slot + S.review ≤ ((view S (fallenCell S s.slot b)).action 1).unlockAt
  rw [fall]
  exact unlock

set_option exponentiation.threshold 512 in
/-- **A gate can construct its own fallback in the kernel.** Try distinct
lifetimes, more than the number of transactions already consumed. On success,
supply only the chosen fresh message in the transaction's names table. -/
theorem kernel_fallback {P : Type} {be : Backend P} {S : Setup} (cfg : Config)
    {s : L2State} {k : Key} {v : VkAccount} (g : get k s.accounts = some (.vk v))
    (hb : FallbackProves be S v.vk) (funds : solvent v.port = true) (vault : solvent s.vault = true)
    {b : Cell} (open_ : v.commitment = b.digest) (wait : Waiting b)
    (late : b.deadline.toNat < s.slot) (hs : s.slot < 2 ^ 62)
    (chainId : Digest) {deployed : List Key} (address : recipientKey (addressWords k) = k)
    (ordinary : k ∉ programKeys deployed) {nonces : List (BitVec 64)}
    (distinct : nonces.Nodup) (room : s.done.length < nonces.length) (ev : Evidence P) :
    let msgs := nonces.map (gateMessage chainId k)
    (∃ m ∈ msgs, txDigest m ∉ s.done ∧ ∃ p s',
      apply { cfg with names := gateTable chainId deployed [m] } be s
        (.exec ⟨txDigest m, [], ev, [⟨k, (fallenCell S s.slot b).digest, [], p, 0⟩], [], 0⟩) = some s' ∧
      get k s'.accounts = some (.vk { v with commitment := (fallenCell S s.slot b).digest, nonce := v.nonce + 1 }) ∧
      InferenceGate.Step S.timing s.slot 0 (view S b) (view S (fallenCell S s.slot b)) 0 ∧
      (fallenCell S s.slot b).status = 3#64 ∧ s.slot + S.review ≤ (fallenCell S s.slot b).unlockAt.toNat) ∨
    MessageCollision msgs := by
  intro msgs
  rcases FallbackNames.of_kernel (chainId := chainId) address ordinary distinct cfg with names | collision
  · have capacity : (s.done.filter fun tx => (msgs.map txDigest).contains tx).length < (msgs.map txDigest).length := by
      apply Nat.lt_of_le_of_lt (List.length_filter_le _ _)
      simpa only [msgs, List.length_map] using room
    obtain ⟨tx, mem, fresh, -⟩ := names.fresh (done := s.done) capacity
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp mem
    have one : FallbackNames { cfg with names := gateTable chainId deployed [m] } k [txDigest m] := by
      refine ⟨by simp, fun t mt => ?_⟩
      obtain rfl := List.mem_singleton.mp mt
      refine gateTable_names (fun x hx => ?_) List.mem_cons_self
      obtain rfl := List.mem_singleton.mp hx
      obtain ⟨n, -, rfl⟩ := List.mem_map.mp hm
      rw [gateAccounts_message address, ite_eq_right ordinary]
    have empty : s.done.filter (fun t => [txDigest m].contains t) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t mt
      obtain ⟨mem, yes⟩ := List.mem_filter.mp mt
      obtain rfl := List.mem_singleton.mp (List.contains_iff_mem.mp yes)
      exact fresh mem
    obtain ⟨t, mt, -, -, run⟩ := gate_fallback g hb funds vault open_ wait late hs one (by rw [empty]; exact Nat.zero_lt_succ 0) ev
    obtain rfl := List.mem_singleton.mp mt
    exact .inl ⟨m, hm, fresh, run⟩
  · exact .inr collision

#assert_std_axioms readLE_word readNonce_message readKey_message gateAccounts_message gateTable_names
  FallbackNames.of_kernel tooth_kernel_reserves_names tooth_fallback_program_key tooth_fallback_wrong_instance kernel_fallback

#assert_std_axioms GatePayment.pays payBackend_pays payment_to_new_address
#assert_std_axioms fallback_complete substituted_payee gate_key written_ledger transfer_credit transfer_credit_or_collision
#assert_std_axioms creditLamports_holds called_legs TransferRuns.of_replayed unwritten_vk leg_was_vk payment_lands payBackend_builtin payBackend_replays pays_new gate_release_lands tooth_transfer_without_writes FallbackNames.of_book
#assert_std_axioms tooth_transfer_to_a_new_address gate_release FallbackNames.fresh tooth_duplicate_fallback_name gate_fallback

end PanZk.Zkvm.InferenceGateComplete
