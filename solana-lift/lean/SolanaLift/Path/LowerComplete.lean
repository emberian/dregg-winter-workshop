import SolanaLift.Path.LowerPath
import Dsig.Compiler.SlabRun

/-!
# A path whose conditions hold has a satisfying witness

`pathCircuit_sound` reads a satisfying witness of a path circuit back as a run of the path. This
module is the converse: for every environment in which the path's conditions hold, the circuit
the lowering built has a satisfying witness whose public words are the atoms' values followed by
the published outputs' values (`pathCircuit_complete`). With `Circuit.run_eq` that witness is
what running the circuit's definitions computes from the atom words
(`pathCircuit_run_sat`): the prover's witness is the circuit's own `SLRN` run, and it satisfies
the circuit exactly when the conditions hold.

## Completing a builder

`SlabComp m Pre Post`: from any state whose rows read only words below its next word
(`StScoped`) and hold under `w`, with `Pre` of that next word and `w`, some `w'` that agrees with
`w` below the next word (`Agree`) makes every row of the resulting state hold, the result is
scoped, and `Post` holds of the result. Gadgets that commit a word set it to the value its
defining row gives (`SlabComp.alloc`): the carries of a sum (`carryWord`, `carryRow_holds`), an AND.
The rows that check rather than define (the carry's top bit, an equality) hold because their
precondition says the checked fact is true. What a completed builder's outputs evaluate to is
not proved again: `SlabComp.andSound` reads it off the soundness lemma of the same builder, which
applies to the completed witness because its rows hold.

## What is covered

The lowering's completeness is proved for the expressions `Simple` accepts — constants, held
words (atoms and shared subexpressions) and 64-bit `add`, `sub`, `xor`, `mov` of such — and for
the 64-bit conditions of every `JmpCond` on them (`CondSimple`), which is what a path of SPL Token
`TransferChecked` lowers. `PathSpec.Simple` is a computation; `solana-lift-path` evaluates it.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.Decompile Trjitt.Decompile.Sym
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabCall (linWords rowWords mulWords upd eval_congr row_sat_congr
  mul_sat_congr carryWord carryWord_bit)
open PanZk.Zkvm.Word256

set_option autoImplicit false

/-! ## Scoped forms and states -/

/-- Every word `l` reads is below `n`. -/
def LinLt (n : Nat) (l : SlabLin) : Prop := ∀ i ∈ linWords l, i < n

/-- Every row of `s` reads only words below its next word. -/
def StScoped (s : SlabSt) : Prop :=
  (∀ r ∈ s.rowsRev, ∀ i ∈ rowWords r, i < s.nextWord) ∧
    ∀ r ∈ s.mulRowsRev, ∀ i ∈ mulWords r, i < s.nextWord

/-- `w'` is `w` below `n`. -/
def Agree (n : Nat) (w w' : Nat → BitVec 64) : Prop := ∀ i, i < n → w' i = w i

theorem LinLt.mono {n n' : Nat} {l : SlabLin} (h : LinLt n l) (hn : n ≤ n') : LinLt n' l :=
  fun i hi => Nat.lt_of_lt_of_le (h i hi) hn

theorem LinLt.eval_eq {n : Nat} {l : SlabLin} {w w' : Nat → BitVec 64} (h : LinLt n l)
    (ha : Agree n w w') : l.eval w' = l.eval w :=
  eval_congr fun i hi => ha i (h i hi)

theorem LinLt.xor {n : Nat} {a b : SlabLin} (ha : LinLt n a) (hb : LinLt n b) :
    LinLt n (a.xor b) := by
  intro i hi
  simp only [linWords, SlabLin.xor, List.map_append, List.mem_append] at hi
  rcases hi with h | h
  · exact ha i h
  · exact hb i h

theorem LinLt.not {n : Nat} {a : SlabLin} (ha : LinLt n a) : LinLt n a.not := ha

theorem LinLt.const (n : Nat) (c : BitVec 64) : LinLt n (SlabLin.const c) := by
  intro i hi; simp [linWords, SlabLin.const] at hi

theorem LinLt.zero (n : Nat) : LinLt n SlabLin.zero := by
  intro i hi; simp [linWords, SlabLin.zero] at hi

theorem LinLt.shift {n i : Nat} (op : SlabShiftOp) (h : i < n) : LinLt n (SlabLin.shift i op) := by
  intro j hj; simp only [linWords, SlabLin.shift, List.map_cons, List.map_nil,
    List.mem_singleton] at hj; omega

theorem LinLt.word {n i : Nat} (h : i < n) : LinLt n (SlabLin.word i) := by
  intro j hj; simp only [linWords, SlabLin.word, List.map_cons, List.map_nil,
    List.mem_singleton] at hj; omega

theorem rowWords_lt {n : Nat} {r : SlabAndRow} (ha : LinLt n r.a) (hb : LinLt n r.b)
    (hc : LinLt n r.c) : ∀ i ∈ rowWords r, i < n := by
  intro i hi
  simp only [rowWords, List.mem_append] at hi
  rcases hi with (h | h) | h
  · exact ha i h
  · exact hb i h
  · exact hc i h

theorem Agree.refl (n : Nat) (w : Nat → BitVec 64) : Agree n w w := fun _ _ => rfl

theorem Agree.trans {n n' : Nat} {w1 w2 w3 : Nat → BitVec 64} (h1 : Agree n w1 w2)
    (h2 : Agree n' w2 w3) (hn : n ≤ n') : Agree n w1 w3 :=
  fun i hi => (h2 i (Nat.lt_of_lt_of_le hi hn)).trans (h1 i hi)

theorem agree_upd (n : Nat) (w : Nat → BitVec 64) (v : BitVec 64) : Agree n w (upd w n v) :=
  fun i hi => by simp [upd, Nat.ne_of_lt hi]

theorem rowsSat_agree {s : SlabSt} {w w' : Nat → BitVec 64} (hs : StScoped s)
    (ha : Agree s.nextWord w w') (h : s.RowsSat w) : s.RowsSat w' :=
  ⟨fun r hr => (row_sat_congr fun i hi => (ha i (hs.1 r hr i hi)).symm).1 (h.1 r hr),
   fun r hr => (mul_sat_congr fun i hi => (ha i (hs.2 r hr i hi)).symm).1 (h.2 r hr)⟩

/-! ## The judgment -/

/-- `m` can be completed (module docs). -/
def SlabComp {α : Type} (m : SlabM α) (Pre : Nat → (Nat → BitVec 64) → Prop)
    (Post : Nat → (Nat → BitVec 64) → α → Prop) : Prop :=
  ∀ s w, StScoped s → s.RowsSat w → Pre s.nextWord w →
    StScoped (m.run s).2 ∧ ∃ w', Agree s.nextWord w w' ∧ (m.run s).2.RowsSat w' ∧
      Post (m.run s).2.nextWord w' (m.run s).1

/-- A fact about the words below `n` that later words do not change. -/
def Stable (F : Nat → (Nat → BitVec 64) → Prop) : Prop :=
  ∀ n n' w w', n ≤ n' → Agree n w w' → F n w → F n' w'

theorem SlabComp.pure' {α : Type} (a : α) {Pre : Nat → (Nat → BitVec 64) → Prop}
    {Post : Nat → (Nat → BitVec 64) → α → Prop} (h : ∀ n w, Pre n w → Post n w a) :
    SlabComp (Pure.pure a : SlabM α) Pre Post :=
  fun _ w hs hr hp => ⟨hs, w, Agree.refl _ w, hr, h _ _ hp⟩

/-- Sequencing, with a fact `Q` of the first result that does not depend on the witness. -/
theorem SlabComp.bindS {α β : Type} {m : SlabM α} {k : α → SlabM β}
    {Pre : Nat → (Nat → BitVec 64) → Prop} {Q : α → Prop}
    {Mid : Nat → (Nat → BitVec 64) → α → Prop} {Post : Nat → (Nat → BitVec 64) → β → Prop}
    (hm : SlabComp m Pre (fun n w a => Q a ∧ Mid n w a))
    (hk : ∀ a, Q a → SlabComp (k a) (fun n w => Mid n w a) Post) :
    SlabComp (m >>= k) Pre Post := by
  intro s w hs hr hp
  obtain ⟨hs1, w1, ha1, hr1, hq, hm1⟩ := hm s w hs hr hp
  obtain ⟨hs2, w2, ha2, hr2, hk2⟩ := hk _ hq _ w1 hs1 hr1 hm1
  simp only [SlabM.run_bind]
  exact ⟨hs2, w2, ha1.trans ha2 (m.lawful s).next_le, hr2, hk2⟩

theorem SlabComp.bind' {α β : Type} {m : SlabM α} {k : α → SlabM β}
    {Pre : Nat → (Nat → BitVec 64) → Prop}
    {Mid : Nat → (Nat → BitVec 64) → α → Prop} {Post : Nat → (Nat → BitVec 64) → β → Prop}
    (hm : SlabComp m Pre Mid) (hk : ∀ a, SlabComp (k a) (fun n w => Mid n w a) Post) :
    SlabComp (m >>= k) Pre Post :=
  SlabComp.bindS (Q := fun _ => True) (fun s w hs hr hp => by
    obtain ⟨h1, w', h2, h3, h4⟩ := hm s w hs hr hp
    exact ⟨h1, w', h2, h3, trivial, h4⟩) fun a _ => hk a

theorem SlabComp.weaken {α : Type} {m : SlabM α} {Pre : Nat → (Nat → BitVec 64) → Prop}
    {Post Post' : Nat → (Nat → BitVec 64) → α → Prop} (h : SlabComp m Pre Post)
    (himp : ∀ n w a, Post n w a → Post' n w a) : SlabComp m Pre Post' := by
  intro s w hs hr hp
  obtain ⟨h1, w', h2, h3, h4⟩ := h s w hs hr hp
  exact ⟨h1, w', h2, h3, himp _ _ _ h4⟩

theorem SlabComp.pre {α : Type} {m : SlabM α} {Pre Pre' : Nat → (Nat → BitVec 64) → Prop}
    {Post : Nat → (Nat → BitVec 64) → α → Prop} (h : SlabComp m Pre Post)
    (himp : ∀ n w, Pre' n w → Pre n w) : SlabComp m Pre' Post :=
  fun s w hs hr hp => h s w hs hr (himp _ _ hp)

/-- A stable fact holds through any completed builder. -/
theorem SlabComp.frame {α : Type} {m : SlabM α} {Pre : Nat → (Nat → BitVec 64) → Prop}
    {Post : Nat → (Nat → BitVec 64) → α → Prop} {F : Nat → (Nat → BitVec 64) → Prop}
    (h : SlabComp m Pre Post) (hF : Stable F) :
    SlabComp m (fun n w => Pre n w ∧ F n w) (fun n w a => Post n w a ∧ F n w) := by
  intro s w hs hr ⟨hp, hf⟩
  obtain ⟨h1, w', h2, h3, h4⟩ := h s w hs hr hp
  exact ⟨h1, w', h2, h3, h4, hF _ _ _ _ (m.lawful s).next_le h2 hf⟩

/-- What the soundness lemma of the builder says of its result holds of the completed witness:
its rows hold. `F` (stable) carries the soundness lemma's hypotheses to that witness. -/
theorem SlabComp.andSound {α : Type} {m : SlabM α} {Pre : Nat → (Nat → BitVec 64) → Prop}
    {Post : Nat → (Nat → BitVec 64) → α → Prop} {F : Nat → (Nat → BitVec 64) → Prop}
    {P : (Nat → BitVec 64) → α → Prop}
    (hm : SlabComp m Pre Post) (hF : Stable F) (hs : ∀ n w, F n w → SlabSound w m (P w)) :
    SlabComp m (fun n w => Pre n w ∧ F n w) (fun n w a => Post n w a ∧ P w a) := by
  intro s w hsc hr ⟨hp, hf⟩
  obtain ⟨hs1, w1, ha, hr1, hq⟩ := hm s w hsc hr hp
  exact ⟨hs1, w1, ha, hr1, hq, (hs _ w1 (hF _ _ _ _ (m.lawful s).next_le ha hf)).hold s hr1⟩

theorem stable_true : Stable (fun _ _ => True) := fun _ _ _ _ _ _ _ => trivial

theorem stable_lin1 (l : SlabLin) (P : BitVec 64 → Prop) :
    Stable (fun n w => LinLt n l ∧ P (l.eval w)) :=
  fun _ _ _ _ hn ha h => ⟨h.1.mono hn, by rw [h.1.eval_eq ha]; exact h.2⟩

theorem stable_lin2 (x y : SlabLin) (P : BitVec 64 → BitVec 64 → Prop) :
    Stable (fun n w => LinLt n x ∧ LinLt n y ∧ P (x.eval w) (y.eval w)) :=
  fun _ _ _ _ hn ha h => ⟨h.1.mono hn, h.2.1.mono hn, by
    rw [h.1.eval_eq ha, h.2.1.eval_eq ha]; exact h.2.2⟩

theorem Stable.and {F G : Nat → (Nat → BitVec 64) → Prop} (hF : Stable F) (hG : Stable G) :
    Stable (fun n w => F n w ∧ G n w) :=
  fun n n' w w' hn ha h => ⟨hF n n' w w' hn ha h.1, hG n n' w w' hn ha h.2⟩

/-- A builder that commits one word and emits `rows` of it: the word takes `val` of the
witness below it. -/
theorem SlabComp.alloc {β : Type} {m : SlabM β} (rows : Nat → List SlabAndRow) (ret : Nat → β)
    (hm : ∀ s : SlabSt, m.run s = (ret s.nextWord,
      { s with nextWord := s.nextWord + 1, rowsRev := (rows s.nextWord).reverse ++ s.rowsRev }))
    (val : (Nat → BitVec 64) → BitVec 64)
    {Pre : Nat → (Nat → BitVec 64) → Prop} {Post : Nat → (Nat → BitVec 64) → β → Prop}
    (hscope : ∀ n w, Pre n w → ∀ r ∈ rows n, ∀ i ∈ rowWords r, i < n + 1)
    (hrows : ∀ n w, Pre n w → ∀ r ∈ rows n, r.Sat (upd w n (val w)))
    (hpost : ∀ n w, Pre n w → Post (n + 1) (upd w n (val w)) (ret n)) :
    SlabComp m Pre Post := by
  intro s w hs hr hp
  rw [hm s]
  have ha := agree_upd s.nextWord w (val w)
  have hr' := rowsSat_agree hs ha hr
  refine ⟨⟨fun r hr1 i hi => ?_, fun r hr1 i hi => Nat.lt_succ_of_lt (hs.2 r hr1 i hi)⟩,
    upd w s.nextWord (val w), ha, ⟨fun r hr1 => ?_, hr'.2⟩, hpost _ _ hp⟩
  · rcases List.mem_append.1 hr1 with h | h
    · exact hscope _ _ hp r (List.mem_reverse.1 h) i hi
    · exact Nat.lt_succ_of_lt (hs.1 r h i hi)
  · rcases List.mem_append.1 hr1 with h | h
    · exact hrows _ _ hp r (List.mem_reverse.1 h)
    · exact hr'.1 r h

/-- One row that holds of the words below the next one. -/
theorem SlabComp.row (r : SlabAndRow) {Pre : Nat → (Nat → BitVec 64) → Prop}
    {Post : Nat → (Nat → BitVec 64) → Unit → Prop}
    (hscope : ∀ n w, Pre n w → ∀ i ∈ rowWords r, i < n) (hsat : ∀ n w, Pre n w → r.Sat w)
    (hpost : ∀ n w, Pre n w → Post n w ()) : SlabComp (emitRow r) Pre Post := by
  intro s w hs hr hp
  refine ⟨⟨fun r' hr' i hi => ?_, hs.2⟩, w, Agree.refl _ w, ⟨fun r' hr' => ?_, hr.2⟩, hpost _ _ hp⟩
  · rcases List.mem_cons.1 hr' with rfl | h
    · exact hscope _ _ hp i hi
    · exact hs.1 r' h i hi
  · rcases List.mem_cons.1 hr' with rfl | h
    · exact hsat _ _ hp
    · exact hr.1 r' h

/-! ## The carry row holds of the carries -/

theorem carry_in_bit (A B ci : BitVec 64) (hci : ∀ i, 0 < i → ci.getLsbD i = false) (i : Nat)
    (hi : i < 64) :
    ((carryWord A B (ci.getLsbD 0) <<< 1) ^^^ ci).getLsbD i = BitVec.carry i A B (ci.getLsbD 0) := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
  cases i with
  | zero => simp [BitVec.carry_zero]
  | succ k =>
    rw [hci (k + 1) (by omega), Nat.add_sub_cancel, carryWord_bit A B _ k (by omega)]
    simp [hi]

theorem carry_complete (A B ci : BitVec 64) (hci : ∀ i, 0 < i → ci.getLsbD i = false) :
    ((A ^^^ ((carryWord A B (ci.getLsbD 0) <<< 1) ^^^ ci)) &&&
        (B ^^^ ((carryWord A B (ci.getLsbD 0) <<< 1) ^^^ ci))) ^^^
      (carryWord A B (ci.getLsbD 0) ^^^ ((carryWord A B (ci.getLsbD 0) <<< 1) ^^^ ci)) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hL := carry_in_bit A B ci hci i hi
  have hC := carryWord_bit A B (ci.getLsbD 0) i hi
  generalize (carryWord A B (ci.getLsbD 0) <<< 1) ^^^ ci = L at hL ⊢
  generalize carryWord A B (ci.getLsbD 0) = C at hC ⊢
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, hL, hC,
    BitVec.carry_succ]
  cases A.getLsbD i <;> cases B.getLsbD i <;> cases BitVec.carry i A B (ci.getLsbD 0) <;> rfl

/-- The carry row of `a + b + cin` holds when its word is the carries. -/
theorem carryRow_holds (a b cin : SlabLin) (c : Nat) (w : Nat → BitVec 64)
    (hci : ∀ i, 0 < i → (cin.eval w).getLsbD i = false)
    (hc : w c = carryWord (a.eval w) (b.eval w) ((cin.eval w).getLsbD 0)) :
    (carryRow a b cin c).Sat w := by
  simp only [carryRow, SlabAndRow.Sat, eval_xor, eval_word, eval_sl1]
  rw [hc]
  exact carry_complete _ _ _ hci

theorem topBitRow_holds {c : Nat} {v : BitVec 64} {w : Nat → BitVec 64} (h : w c >>> 63 = v) :
    (topBitRow .always c v).Sat w := by
  show (SlabLin.zero.eval w &&& SlabLin.zero.eval w) ^^^ ((sr63 c).xor (SlabLin.const v)).eval w = 0#64
  rw [eval_zero, eval_xor, eval_sr63, eval_const, h]
  simp

/-- The carry word's top bit is the carry out of `A + B + c0`. -/
theorem carryWord_top (A B : BitVec 64) (c0 : Bool) :
    (carryWord A B c0 >>> 63).toNat =
      if 2 ^ 64 ≤ A.toNat + B.toNat + c0.toNat then 1 else 0 := by
  have h63 := carryWord_bit A B c0 63 (by decide)
  rw [BitVec.carry, Nat.mod_eq_of_lt A.isLt, Nat.mod_eq_of_lt B.isLt] at h63
  have hc : (carryWord A B c0 >>> 63).toNat = ((carryWord A B c0).getLsbD 63).toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.getLsbD,
      Nat.testBit_eq_decide_div_mod_eq]
    have := (carryWord A B c0).isLt
    have : (carryWord A B c0).toNat / 2 ^ 63 < 2 := by omega
    by_cases hh : (carryWord A B c0).toNat / 2 ^ 63 % 2 = 1 <;> simp [hh] <;> omega
  rw [hc, h63, show (2 : Nat) ^ (63 + 1) = 2 ^ 64 from rfl]
  by_cases hh : 2 ^ 64 ≤ A.toNat + B.toNat + c0.toNat
  · simp [hh]
  · simp [hh]

/-! ## Gadgets -/

theorem carryRow_lt {n : Nat} {a b cin : SlabLin} (ha : LinLt n a) (hb : LinLt n b)
    (hc : LinLt n cin) : ∀ i ∈ rowWords (carryRow a b cin n), i < n + 1 := by
  have hn : LinLt (n + 1) ((sl1 n).xor cin) := (LinLt.shift _ (Nat.lt_succ_self n)).xor (hc.mono (by omega))
  exact rowWords_lt ((ha.mono (by omega)).xor hn) ((hb.mono (by omega)).xor hn)
    ((LinLt.word (Nat.lt_succ_self n)).xor hn)

theorem carryRow_upd {n : Nat} {a b cin : SlabLin} (w : Nat → BitVec 64) (ha : LinLt n a)
    (hb : LinLt n b) (hc : LinLt n cin)
    (hci : ∀ w : Nat → BitVec 64, ∀ i, 0 < i → (cin.eval w).getLsbD i = false) :
    (carryRow a b cin n).Sat
      (upd w n (carryWord (a.eval w) (b.eval w) ((cin.eval w).getLsbD 0))) := by
  have hag := agree_upd n w (carryWord (a.eval w) (b.eval w) ((cin.eval w).getLsbD 0))
  apply carryRow_holds _ _ _ _ _ (hci _)
  rw [ha.eval_eq hag, hb.eval_eq hag, hc.eval_eq hag]
  simp [upd]

theorem zero_cin : ∀ w : Nat → BitVec 64, ∀ i, 0 < i → (SlabLin.zero.eval w).getLsbD i = false :=
  fun w i hi => by rw [eval_zero]; exact zero_bits i hi

theorem one_cin : ∀ w : Nat → BitVec 64, ∀ i, 0 < i →
    ((SlabLin.const 1#64).eval w).getLsbD i = false :=
  fun w i hi => by rw [eval_const]; exact one_bits i hi

theorem addL_comp (a b cin : SlabLin)
    (hci : ∀ w : Nat → BitVec 64, ∀ i, 0 < i → (cin.eval w).getLsbD i = false) :
    SlabComp (addL a b cin) (fun n _ => LinLt n a ∧ LinLt n b ∧ LinLt n cin)
      (fun n _ r => LinLt n r.1) :=
  SlabComp.alloc (fun c => [carryRow a b cin c]) (fun c => ((a.xor b).xor ((sl1 c).xor cin), c))
    (fun _ => rfl) (fun w => carryWord (a.eval w) (b.eval w) ((cin.eval w).getLsbD 0))
    (fun n _ h r hr => by
      rw [List.mem_singleton.1 hr]; exact carryRow_lt h.1 h.2.1 h.2.2)
    (fun n w h r hr => by
      rw [List.mem_singleton.1 hr]; exact carryRow_upd w h.1 h.2.1 h.2.2 hci)
    (fun n _ h => ((h.1.mono (by omega)).xor (h.2.1.mono (by omega))).xor
      ((LinLt.shift _ (Nat.lt_succ_self n)).xor (h.2.2.mono (by omega))))

theorem add64_comp (a b : SlabLin) :
    SlabComp (add64 a b) (fun n _ => LinLt n a ∧ LinLt n b) (fun n _ r => LinLt n r) :=
  ((addL_comp a b SlabLin.zero zero_cin).pre fun n _ h => ⟨h.1, h.2, LinLt.zero n⟩).bind'
    fun _ => SlabComp.pure' _ fun _ _ h => h

theorem sub64_comp (a b : SlabLin) :
    SlabComp (sub64 a b) (fun n _ => LinLt n a ∧ LinLt n b) (fun n _ r => LinLt n r) :=
  ((addL_comp a b.not (SlabLin.const 1#64) one_cin).pre
    fun n _ h => ⟨h.1, h.2.not, LinLt.const n _⟩).bind' fun _ => SlabComp.pure' _ fun _ _ h => h

theorem andL_comp (a b : SlabLin) :
    SlabComp (andL a b) (fun n _ => LinLt n a ∧ LinLt n b) (fun n _ r => LinLt n r) :=
  SlabComp.alloc (fun v => [⟨a, b, SlabLin.word v⟩]) (fun v => SlabLin.word v) (fun _ => rfl)
    (fun w => a.eval w &&& b.eval w)
    (fun n _ h r hr => by
      rw [List.mem_singleton.1 hr]
      exact rowWords_lt (h.1.mono (by omega)) (h.2.mono (by omega)) (LinLt.word (by omega)))
    (fun n w h r hr => by
      rw [List.mem_singleton.1 hr]
      have hag := agree_upd n w (a.eval w &&& b.eval w)
      show (a.eval _ &&& b.eval _) ^^^ (SlabLin.word n).eval _ = 0#64
      rw [h.1.eval_eq hag, h.2.eval_eq hag, eval_word]
      simp [upd])
    (fun n _ _ => LinLt.word (by omega))

/-- `x ≠ 0`: the carry out of `x + (2^64 - 1)` is set. -/
theorem assertNonZeroL_comp (l : SlabLin) :
    SlabComp (assertNonZeroL l) (fun n w => LinLt n l ∧ l.eval w ≠ 0#64) (fun _ _ _ => True) :=
  SlabComp.alloc
    (fun c => [carryRow l (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero c, topBitRow .always c 1#64])
    (fun _ => ()) (fun _ => rfl)
    (fun w => carryWord (l.eval w) ((SlabLin.const (BitVec.allOnes 64)).eval w)
      ((SlabLin.zero.eval w).getLsbD 0))
    (fun n _ h r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact carryRow_lt h.1 (LinLt.const n _) (LinLt.zero n)
      · exact rowWords_lt (LinLt.zero _) (LinLt.zero _)
          ((LinLt.shift _ (Nat.lt_succ_self n)).xor (LinLt.const _ _)))
    (fun n w h r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact carryRow_upd w h.1 (LinLt.const n _) (LinLt.zero n) zero_cin
      · apply topBitRow_holds
        apply BitVec.eq_of_toNat_eq
        simp only [upd, ↓reduceIte]
        rw [carryWord_top, eval_const, eval_zero, BitVec.toNat_allOnes]
        have : (l.eval w).toNat ≠ 0 := fun h0 => h.2 (BitVec.eq_of_toNat_eq h0)
        have : 2 ^ 64 ≤ (l.eval w).toNat + (2 ^ 64 - 1) + ((0#64).getLsbD 0).toNat := by
          simp; omega
        rw [ite_eq_left_iff.2 fun h => absurd this h]; rfl)
    (fun _ _ _ => trivial)

/-- `(x < y) = lt`: the carry out of `x + ¬y + 1` is clear exactly when `x < y`. -/
theorem assertLtL_comp (x y : SlabLin) (lt : Bool) :
    SlabComp (assertLtL x y lt)
      (fun n w => LinLt n x ∧ LinLt n y ∧ decide ((x.eval w).toNat < (y.eval w).toNat) = lt)
      (fun _ _ _ => True) :=
  SlabComp.alloc
    (fun c => [carryRow x y.not (SlabLin.const 1#64) c, topBitRow .always c (if lt then 0#64 else 1#64)])
    (fun _ => ()) (fun _ => rfl)
    (fun w => carryWord (x.eval w) (y.not.eval w) (((SlabLin.const 1#64).eval w).getLsbD 0))
    (fun n _ h r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact carryRow_lt h.1 h.2.1.not (LinLt.const n _)
      · exact rowWords_lt (LinLt.zero _) (LinLt.zero _)
          ((LinLt.shift _ (Nat.lt_succ_self n)).xor (LinLt.const _ _)))
    (fun n w h r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact carryRow_upd w h.1 h.2.1.not (LinLt.const n _) one_cin
      · apply topBitRow_holds
        apply BitVec.eq_of_toNat_eq
        simp only [upd, ↓reduceIte]
        rw [carryWord_top, eval_not, eval_const, BitVec.toNat_not,
          show ((1#64).getLsbD 0).toNat = 1 from rfl]
        have hx := (x.eval w).isLt
        have hy := (y.eval w).isLt
        have hl := h.2.2
        cases lt
        · have : ¬ (x.eval w).toNat < (y.eval w).toNat := by simpa using hl
          have : 2 ^ 64 ≤ (x.eval w).toNat + (2 ^ 64 - 1 - (y.eval w).toNat) + 1 := by omega
          simp [this]
        · have : (x.eval w).toNat < (y.eval w).toNat := by simpa using hl
          have : ¬ 2 ^ 64 ≤ (x.eval w).toNat + (2 ^ 64 - 1 - (y.eval w).toNat) + 1 := by omega
          simp [this])
    (fun _ _ _ => trivial)

theorem assertEqL_comp (x y : SlabLin) (eq : Bool) :
    SlabComp (assertEqL x y eq)
      (fun n w => LinLt n x ∧ LinLt n y ∧ decide (x.eval w = y.eval w) = eq)
      (fun _ _ _ => True) := by
  unfold assertEqL
  cases eq
  · refine (assertNonZeroL_comp _).pre fun n w h => ⟨h.1.xor h.2.1, ?_⟩
    rw [eval_xor]
    intro hz
    have := h.2.2
    simp only [decide_eq_false_iff_not] at this
    exact this (BitVec.xor_eq_zero_iff.1 hz)
  · exact SlabComp.row _ (fun n _ h => rowWords_lt (LinLt.zero _) (LinLt.zero _) (h.1.xor h.2.1))
      (fun n w h => (eqLin_sat_iff w x y).2 (by simpa using h.2.2)) fun _ _ _ => trivial

theorem assertAndL_comp (x y : SlabLin) (nz : Bool) :
    SlabComp (assertAndL x y nz)
      (fun n w => LinLt n x ∧ LinLt n y ∧ decide (x.eval w &&& y.eval w ≠ 0#64) = nz)
      (fun _ _ _ => True) := by
  unfold assertAndL
  cases nz
  · exact SlabComp.row _ (fun n _ h => rowWords_lt h.1 h.2.1 (LinLt.zero _))
      (fun n w h => (andZero_sat_iff w x y).2 (by simpa using h.2.2)) fun _ _ _ => trivial
  · have h1 := ((andL_comp x y).andSound (F := fun _ _ => True) stable_true
        (fun _ w _ => andL_sound w x y)).frame (stable_lin2 x y fun a b => a &&& b ≠ 0#64)
    refine SlabComp.bind' (h1.pre fun n w h => ⟨⟨⟨h.1, h.2.1⟩, trivial⟩, h.1, h.2.1,
      by simpa using h.2.2⟩) fun v => ?_
    exact (assertNonZeroL_comp v).pre fun n w h => ⟨h.1.1, by rw [h.1.2]; exact h.2.2.2⟩

theorem dec_of {p q : Prop} [Decidable p] [Decidable q] {t : Bool} (h : decide p = t)
    (hpq : p ↔ q) : decide q = t :=
  (decide_eq_decide.mpr hpq.symm).trans h

theorem dec_of_not {p q : Prop} [Decidable p] [Decidable q] {t : Bool} (h : decide p = t)
    (hpq : q ↔ ¬ p) : decide q = !t := by
  cases t <;> simp_all

theorem LinLt.flip {n : Nat} {l : SlabLin} (h : LinLt n l) : LinLt n (flipL l) :=
  h.xor (LinLt.const n _)

/-- A 64-bit condition that holds of the operands' values: the rows `jcc64W` asserts hold. -/
theorem jcc64W_comp (c : JmpCond) (x y : SlabLin) (a b : UInt64) (t : Bool)
    (ht : evalJcc64 c a b = t) :
    SlabComp (jcc64W c x y t)
      (fun n w => LinLt n x ∧ LinLt n y ∧ x.eval w = a.toBitVec ∧ y.eval w = b.toBitVec)
      (fun _ _ _ => True) := by
  have hab : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt
  have hba : b < a ↔ b.toNat < a.toNat := UInt64.lt_iff_toNat_lt
  cases c with
  | eq =>
    refine (assertEqL_comp x y t).pre fun n w h => ⟨h.1, h.2.1, ?_⟩
    rw [h.2.2.1, h.2.2.2, ← beq_dec]; exact ht
  | ne =>
    refine (assertEqL_comp x y _).pre fun n w h => ⟨h.1, h.2.1, ?_⟩
    simp only [evalJcc64, bne_eq_not_beq] at ht
    rw [h.2.2.1, h.2.2.2, ← beq_dec, ← ht, Bool.not_not]
  | lt =>
    refine (assertLtL_comp x y t).pre fun n w h => ⟨h.1, h.2.1, ?_⟩
    simp only [evalJcc64] at ht
    rw [h.2.2.1, h.2.2.2, toNat_bv, toNat_bv]; exact dec_of ht hab
  | ge =>
    refine (assertLtL_comp x y _).pre fun n w h => ⟨h.1, h.2.1, ?_⟩
    simp only [evalJcc64] at ht
    rw [h.2.2.1, h.2.2.2, toNat_bv, toNat_bv]
    exact dec_of_not ht (by rw [GE.ge, UInt64.not_le]; exact hab.symm)
  | gt =>
    refine (assertLtL_comp y x t).pre fun n w h => ⟨h.2.1, h.1, ?_⟩
    simp only [evalJcc64] at ht
    rw [h.2.2.1, h.2.2.2, toNat_bv, toNat_bv]; exact dec_of ht hba
  | le =>
    refine (assertLtL_comp y x _).pre fun n w h => ⟨h.2.1, h.1, ?_⟩
    simp only [evalJcc64] at ht
    rw [h.2.2.1, h.2.2.2, toNat_bv, toNat_bv]
    exact dec_of_not ht (by rw [UInt64.not_le]; exact hba.symm)
  | slt =>
    refine (assertLtL_comp _ _ t).pre fun n w h => ⟨h.1.flip, h.2.1.flip, ?_⟩
    simp only [evalJcc64] at ht
    rw [eval_flipL, eval_flipL, h.2.2.1, h.2.2.2]; exact dec_of ht (ilt a b)
  | sge =>
    refine (assertLtL_comp _ _ _).pre fun n w h => ⟨h.1.flip, h.2.1.flip, ?_⟩
    simp only [evalJcc64] at ht
    rw [eval_flipL, eval_flipL, h.2.2.1, h.2.2.2]
    exact dec_of_not ht (by rw [GE.ge, ile b a, Decidable.not_not])
  | sgt =>
    refine (assertLtL_comp _ _ t).pre fun n w h => ⟨h.2.1.flip, h.1.flip, ?_⟩
    simp only [evalJcc64] at ht
    rw [eval_flipL, eval_flipL, h.2.2.1, h.2.2.2]; exact dec_of ht (ilt b a)
  | sle =>
    refine (assertLtL_comp _ _ _).pre fun n w h => ⟨h.2.1.flip, h.1.flip, ?_⟩
    simp only [evalJcc64] at ht
    rw [eval_flipL, eval_flipL, h.2.2.1, h.2.2.2]
    exact dec_of_not ht (by rw [ile a b, Decidable.not_not])
  | set =>
    refine (assertAndL_comp x y t).pre fun n w h => ⟨h.1, h.2.1, ?_⟩
    simp only [evalJcc64] at ht
    rw [h.2.2.1, h.2.2.2, ← UInt64.toBitVec_and, ← bne0]; exact ht

/-! ## Expressions -/

/-- The operations whose lowering's completeness is proved. -/
def simpleOp : AluOp → Bool
  | .add | .sub | .xor | .mov => true
  | _ => false

/-- The expressions whose lowering's completeness is proved when `keys` are held: constants,
held expressions, and 64-bit `add`, `sub`, `xor`, `mov` of such. -/
def Simple (keys : List E) : E → Bool
  | .k _ => true
  | e@(.alu w32 _ op a b) =>
    decide (e ∈ keys) || (!w32 && simpleOp op && Simple keys a && Simple keys b)
  | e => decide (e ∈ keys)

theorem Simple_mono {keys keys' : List E} (hk : ∀ k ∈ keys, k ∈ keys') :
    ∀ e : E, Simple keys e = true → Simple keys' e = true
  | .k _, _ => rfl
  | .alu w32 imm op a b, h => by
    simp only [Simple, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h ⊢
    exact h.imp (hk _) fun h => ⟨⟨h.1.1, Simple_mono hk a h.1.2⟩, Simple_mono hk b h.2⟩
  | .var _, h | .byte _, h | .rd _ _, h | .bsel _ _, h | .endian _ _, h => by
    simp only [Simple, decide_eq_true_eq] at h ⊢; exact hk _ h
  | .cat .., h => by
    simp only [Simple, decide_eq_true_eq] at h ⊢; exact hk _ h

/-- Every held form reads only words below `n`. -/
def InsLt (n : Nat) (ins : Inputs) : Prop := ∀ p ∈ ins, LinLt n p.2

theorem stable_insLt (ins : Inputs) : Stable (fun n _ => InsLt n ins) :=
  fun _ _ _ _ hn _ h p hp => (h p hp).mono hn

theorem stable_linLt (l : SlabLin) : Stable (fun n _ => LinLt n l) :=
  fun _ _ _ _ hn _ h => h.mono hn

theorem alu64W_comp (ver : Version) (imm : Bool) (op : AluOp) (x y : SlabLin)
    (bk : Option UInt64) (hop : simpleOp op = true) :
    SlabComp (alu64W ver imm op x y bk) (fun n _ => LinLt n x ∧ LinLt n y)
      (fun n _ r => LinLt n r) := by
  cases op <;> simp only [simpleOp, Bool.false_eq_true] at hop
  · exact add64_comp x y
  · simp only [alu64W]
    split
    · exact (sub64_comp y x).pre fun _ _ h => ⟨h.2, h.1⟩
    · exact sub64_comp x y
  · exact SlabComp.pure' _ fun _ _ h => h.1.xor h.2
  · exact SlabComp.pure' _ fun _ _ h => h.2

theorem compileE_comp (ver : Version) (ins : Inputs) (e : E)
    (hs : Simple (ins.map Prod.fst) e = true) :
    SlabComp (compileE ver ins e) (fun n _ => InsLt n ins) (fun n _ l => LinLt n l) := by
  cases hf : ins.find e with
  | some l =>
    unfold compileE
    rw [hf]
    exact SlabComp.pure' _ fun _ _ h => h _ (Inputs.find_mem hf)
  | none =>
    have hnot := Inputs.not_mem_of_find hf
    match e, hs, hf, hnot with
    | .k v, _, hf, _ =>
      rw [compileE, hf]
      exact SlabComp.pure' _ fun n _ _ => LinLt.const n _
    | .alu w32 imm op a b, hs, hf, hnot =>
      simp only [Simple, hnot, decide_false, Bool.false_or, Bool.and_eq_true,
        Bool.not_eq_true'] at hs
      obtain ⟨⟨⟨hw, hop⟩, ha⟩, hb⟩ := hs
      subst hw
      rw [compileE, hf]
      refine SlabComp.bind' (((compileE_comp ver ins a ha).frame (stable_insLt ins)).pre
        fun _ _ h => ⟨h, h⟩) fun x => ?_
      refine SlabComp.bind' (((compileE_comp ver ins b hb).frame (stable_linLt x)).pre
        fun _ _ h => ⟨h.2, h.1⟩) fun y => ?_
      simp only [aluW, Bool.false_eq_true, ↓reduceIte]
      exact (alu64W_comp ver imm op x y _ hop).pre fun _ _ h => ⟨h.2, h.1⟩
    | .var _, hs, _, hnot | .byte _, hs, _, hnot | .rd _ _, hs, _, hnot
    | .bsel _ _, hs, _, hnot | .endian _ _, hs, _, hnot =>
      simp [Simple, hnot] at hs
    | .cat .., hs, _, hnot => simp [Simple, hnot] at hs
termination_by sizeOf e

mutual
theorem shareE_comp (ver : Version) (ins : Inputs) (e : E)
    (hs : Simple (ins.map Prod.fst) e = true) :
    SlabComp (shareE ver ins e) (fun n _ => InsLt n ins)
      (fun n _ r => (∀ k ∈ ins.map Prod.fst, k ∈ r.2.map Prod.fst) ∧ LinLt n r.1 ∧ InsLt n r.2) := by
  unfold shareE
  split
  · rename_i l hf
    exact SlabComp.pure' _ fun _ _ h => ⟨fun _ hk => hk, h _ (Inputs.find_mem hf), h⟩
  · rename_i hf
    refine SlabComp.bindS (Q := fun i => ∀ k ∈ ins.map Prod.fst, k ∈ i.map Prod.fst)
      (Mid := fun n _ i => InsLt n i) (shareKids_comp ver ins e hf hs) fun i hi => ?_
    refine SlabComp.bind' (((compileE_comp ver i e (Simple_mono hi e hs)).frame
      (stable_insLt i)).pre fun _ _ h => ⟨h, h⟩) fun l => ?_
    refine SlabComp.pure' _ fun _ _ h => ⟨fun k hk => List.mem_cons_of_mem _ (hi k hk), h.1,
      fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · exact h.2 p hp
termination_by (sizeOf e, 1)

theorem shareKids_comp (ver : Version) (ins : Inputs) (e : E) (hf : ins.find e = none)
    (hs : Simple (ins.map Prod.fst) e = true) :
    SlabComp (shareKids ver ins e) (fun n _ => InsLt n ins)
      (fun n _ i => (∀ k ∈ ins.map Prod.fst, k ∈ i.map Prod.fst) ∧ InsLt n i) := by
  have hnot := Inputs.not_mem_of_find hf
  match e, hs, hnot with
  | .k _, _, _ =>
    rw [shareKids]; exact SlabComp.pure' _ fun _ _ h => ⟨fun _ hk => hk, h⟩
  | .alu w32 imm op a b, hs, hnot =>
    simp only [Simple, hnot, decide_false, Bool.false_or, Bool.and_eq_true,
      Bool.not_eq_true'] at hs
    obtain ⟨⟨⟨_, _⟩, ha⟩, hb⟩ := hs
    rw [shareKids]
    refine SlabComp.bindS (Q := fun r => ∀ k ∈ ins.map Prod.fst, k ∈ r.2.map Prod.fst)
      (Mid := fun n _ r => InsLt n r.2)
      ((shareE_comp ver ins a ha).weaken fun _ _ _ h => ⟨h.1, h.2.2⟩) fun r hr => ?_
    refine SlabComp.bindS (Q := fun r' => ∀ k ∈ r.2.map Prod.fst, k ∈ r'.2.map Prod.fst)
      (Mid := fun n _ r' => InsLt n r'.2)
      ((shareE_comp ver r.2 b (Simple_mono hr b hb)).weaken fun _ _ _ h => ⟨h.1, h.2.2⟩)
      fun r' hr' => ?_
    exact SlabComp.pure' _ fun _ _ h => ⟨fun k hk => hr' k (hr k hk), h⟩
  | .var _, hs, hnot | .byte _, hs, hnot | .rd _ _, hs, hnot | .bsel _ _, hs, hnot
  | .endian _ _, hs, hnot => simp [Simple, hnot] at hs
  | .cat .., hs, hnot => simp [Simple, hnot] at hs
termination_by (sizeOf e, 0)
end

/-! ## Conditions and outputs -/

/-- Held forms that hold their values in `ρ` and read only words below `n`. -/
def InsOk (ρ : Env) (ins : Inputs) (n : Nat) (w : Nat → BitVec 64) : Prop :=
  InputsHold w ρ ins ∧ InsLt n ins

theorem stable_insOk (ρ : Env) (ins : Inputs) : Stable (InsOk ρ ins) :=
  fun _ _ _ _ hn ha h => ⟨fun e l hm => by rw [(h.2 _ hm).eval_eq ha]; exact h.1 e l hm,
    fun p hp => (h.2 p hp).mono hn⟩

/-- The 64-bit conditions on `Simple` operands. -/
def CondSimple (keys : List E) : Cond → Bool
  | .jcc w32 _ a b _ => !w32 && Simple keys a && Simple keys b

theorem CondSimple_mono {keys keys' : List E} (hk : ∀ k ∈ keys, k ∈ keys') (c : Cond)
    (h : CondSimple keys c = true) : CondSimple keys' c = true := by
  cases c
  simp only [CondSimple, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1, Simple_mono hk _ h.1.2⟩, Simple_mono hk _ h.2⟩

theorem CondSupported_mono {keys keys' : List E} (hk : ∀ k ∈ keys, k ∈ keys') (c : Cond)
    (h : CondSupported keys c = true) : CondSupported keys' c = true := by
  cases c
  simp only [CondSupported, Bool.and_eq_true] at h ⊢
  exact ⟨Supported_mono hk _ h.1, Supported_mono hk _ h.2⟩

/-- A condition that holds in `ρ`: the rows `compileCond` asserts hold. -/
theorem compileCond_comp (ver : Version) (ρ : Env) (hver : ρ.ver = ver) (ins : Inputs) (c : Cond)
    (hs : CondSimple (ins.map Prod.fst) c = true) (hsup : CondSupported (ins.map Prod.fst) c = true)
    (hc : c.holds ρ) :
    SlabComp (compileCond ver ins c) (InsOk ρ ins)
      (fun n w i => (∀ k ∈ ins.map Prod.fst, k ∈ i.map Prod.fst) ∧ InsOk ρ i n w) := by
  cases c with
  | jcc w32 jc a b t =>
  simp only [CondSimple, Bool.and_eq_true, Bool.not_eq_true'] at hs
  obtain ⟨⟨hw, ha⟩, hb⟩ := hs
  subst hw
  simp only [CondSupported, Bool.and_eq_true] at hsup
  have ht : evalJcc64 jc (a.eval ρ) (b.eval ρ) = t := by
    simpa [Cond.holds, evalJcc] using hc
  have hx := (shareE_comp ver ins a ha).andSound (stable_insOk ρ ins)
    (fun _ w h => shareE_sound w ver ρ hver ins h.1 a hsup.1)
  unfold compileCond
  refine SlabComp.bindS (Q := fun x => ∀ k ∈ ins.map Prod.fst, k ∈ x.2.map Prod.fst)
    (Mid := fun n w x => LinLt n x.1 ∧ x.1.eval w = (a.eval ρ).toBitVec ∧ InsOk ρ x.2 n w)
    ((hx.pre fun _ _ h => ⟨h.2, h⟩).weaken fun _ _ _ h =>
      ⟨h.1.1, h.1.2.1, h.2.1, h.2.2.1, h.1.2.2⟩) fun x hxk => ?_
  have hy := ((shareE_comp ver x.2 b (Simple_mono hxk b hb)).andSound (stable_insOk ρ x.2)
    (fun _ w h => shareE_sound w ver ρ hver x.2 h.1 b (Supported_mono hxk b hsup.2))).frame
    (stable_lin1 x.1 fun v => v = (a.eval ρ).toBitVec)
  refine SlabComp.bindS (Q := fun y => ∀ k ∈ x.2.map Prod.fst, k ∈ y.2.map Prod.fst)
    (Mid := fun n w y => LinLt n y.1 ∧ y.1.eval w = (b.eval ρ).toBitVec ∧ InsOk ρ y.2 n w ∧
      LinLt n x.1 ∧ x.1.eval w = (a.eval ρ).toBitVec)
    ((hy.pre fun _ _ h => ⟨⟨h.2.2.2, h.2.2⟩, h.1, h.2.1⟩).weaken fun _ _ _ h =>
      ⟨h.1.1.1, h.1.1.2.1, h.1.2.1, ⟨h.1.2.2.1, h.1.1.2.2⟩, h.2.1, h.2.2⟩) fun y hyk => ?_
  simp only [liftW, Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine SlabComp.bind' (((jcc64W_comp jc x.1 y.1 _ _ t ht).frame (stable_insOk ρ y.2)).pre
    fun _ _ h => ⟨⟨h.2.2.2.1, h.1, h.2.2.2.2, h.2.1⟩, h.2.2.1⟩) fun _ => ?_
  exact SlabComp.pure' _ fun _ _ h => ⟨fun k hk => hyk k (hxk k hk), h.2⟩

theorem checkConds_comp (ver : Version) (ρ : Env) (hver : ρ.ver = ver) (K : List E) :
    ∀ (ins : Inputs) (cs : List Cond), (∀ k ∈ K, k ∈ ins.map Prod.fst) →
    (∀ c ∈ cs, CondSupported K c = true ∧ CondSimple K c = true ∧ c.holds ρ) →
    SlabComp (checkConds ver ins cs) (InsOk ρ ins)
      (fun n w i => (∀ k ∈ K, k ∈ i.map Prod.fst) ∧ InsOk ρ i n w)
  | ins, [], hK, _ => SlabComp.pure' _ fun _ _ h => ⟨hK, h⟩
  | ins, c :: rest, hK, hs => by
    unfold checkConds
    obtain ⟨h1, h2, h3⟩ := hs c List.mem_cons_self
    refine SlabComp.bindS (Q := fun i => ∀ k ∈ ins.map Prod.fst, k ∈ i.map Prod.fst)
      (Mid := fun n w i => InsOk ρ i n w) (compileCond_comp ver ρ hver ins c
        (CondSimple_mono hK c h2) (CondSupported_mono hK c h1) h3) fun i hi => ?_
    exact checkConds_comp ver ρ hver K i rest (fun k hk => hi k (hK k hk))
      fun c hc => hs c (List.mem_cons_of_mem _ hc)

/-- Each output word holds its expression's value. -/
def OutsOk (ρ : Env) (os : List (E × Nat)) (n : Nat) (w : Nat → BitVec 64) : Prop :=
  ∀ p ∈ os, p.2 < n ∧ w p.2 = (p.1.eval ρ).toBitVec

theorem stable_outsOk (ρ : Env) (os : List (E × Nat)) : Stable (OutsOk ρ os) :=
  fun _ _ _ _ hn ha h p hp => ⟨Nat.lt_of_lt_of_le (h p hp).1 hn, by
    rw [ha _ (h p hp).1]; exact (h p hp).2⟩

theorem eqLin_words {n : Nat} {l r : SlabLin} (hl : LinLt n l) (hr : LinLt n r) :
    ∀ i ∈ rowWords (SlabAndRow.eqLin l r), i < n :=
  rowWords_lt (LinLt.zero n) (LinLt.zero n) (hl.xor hr)

theorem checkOuts_comp (ver : Version) (ρ : Env) (hver : ρ.ver = ver) (K : List E) :
    ∀ (ins : Inputs) (os : List (E × Nat)), (∀ k ∈ K, k ∈ ins.map Prod.fst) →
    (∀ p ∈ os, Supported K p.1 = true ∧ Simple K p.1 = true) →
    SlabComp (checkOuts ver ins os) (fun n w => InsOk ρ ins n w ∧ OutsOk ρ os n w)
      (fun _ _ _ => True)
  | _, [], _, _ => SlabComp.pure' _ fun _ _ _ => trivial
  | ins, (e, i) :: rest, hK, hs => by
    unfold checkOuts
    obtain ⟨h1, h2⟩ := hs _ List.mem_cons_self
    have hr := ((shareE_comp ver ins e (Simple_mono hK e h2)).andSound (stable_insOk ρ ins)
      (fun _ w h => shareE_sound w ver ρ hver ins h.1 e (Supported_mono hK e h1))).frame
      (stable_outsOk ρ ((e, i) :: rest))
    refine SlabComp.bindS (Q := fun r => ∀ k ∈ ins.map Prod.fst, k ∈ r.2.map Prod.fst)
      (Mid := fun n w r => (LinLt n r.1 ∧ r.1.eval w = (e.eval ρ).toBitVec) ∧
        InsOk ρ r.2 n w ∧ OutsOk ρ ((e, i) :: rest) n w)
      ((hr.pre fun _ _ h => ⟨⟨h.1.2, h.1⟩, h.2⟩).weaken fun _ _ _ h =>
        ⟨h.1.1.1, ⟨h.1.1.2.1, h.1.2.1⟩, ⟨h.1.2.2.1, h.1.1.2.2⟩, h.2⟩) fun r hrk => ?_
    refine SlabComp.bind' (((SlabComp.row (SlabAndRow.eqLin r.1 (SlabLin.word i))
      (Pre := fun n w => (LinLt n r.1 ∧ r.1.eval w = (e.eval ρ).toBitVec) ∧
        OutsOk ρ ((e, i) :: rest) n w) (Post := fun _ _ _ => True)
      (fun _ _ h => eqLin_words h.1.1 (LinLt.word (h.2 _ List.mem_cons_self).1))
      (fun _ w h => (eqLin_sat_iff w _ _).2 (by
        rw [eval_word, h.1.2, (h.2 _ List.mem_cons_self).2]))
      fun _ _ _ => trivial).frame ((stable_insOk ρ r.2).and (stable_outsOk ρ rest))).pre
      fun _ _ h => ⟨⟨h.1, h.2.2⟩, h.2.1, fun p hp => h.2.2 p (List.mem_cons_of_mem _ hp)⟩)
      fun _ => ?_
    exact (checkOuts_comp ver ρ hver K r.2 rest (fun k hk => hrk k (hK k hk))
      fun p hp => hs p (List.mem_cons_of_mem _ hp)).pre fun _ _ h => h.2

/-! ## The built circuit -/

/-- Every public word and every row of `c` reads only words below its word count, and it has no
uniform blocks and no table reads. -/
def CircScoped (c : SlabCircuit) : Prop :=
  (∀ i ∈ c.pubIoWords, i < c.numWords) ∧ (∀ r ∈ c.andRows, ∀ i ∈ rowWords r, i < c.numWords) ∧
    (∀ r ∈ c.mulRows, ∀ i ∈ mulWords r, i < c.numWords) ∧ c.blocks = [] ∧ c.shoutReads = []

theorem allocRange_idx : ∀ (base n : Nat),
    (allocRangeWords base n).map (·.idx) = List.range' base n
  | _, 0 => rfl
  | base, n + 1 => by
    rw [allocRangeWords, List.map_cons, allocRange_idx (base + 1) n, List.range'_succ]

/-- A circuit that publishes `N` words first and then only constrains: for public values `vals`
satisfying its body's precondition, the built circuit has a satisfying witness, reads only its
own words, and publishes words `0, …, N - 1`. -/
theorem build_pub_complete {α : Type} (N : Nat) (body : WVec N → SlabM α)
    (hnp : ∀ v, NoPub (body v)) (Pre : Nat → (Nat → BitVec 64) → Prop)
    (hb : ∀ v : WVec N, v.words.map (·.idx) = List.range N →
      SlabComp (body v) Pre (fun _ _ _ => True))
    (vals : List (BitVec 64)) (hlen : vals.length = N) (hpre : Pre N fun i => vals.getD i 0#64) :
    ∃ w, (SlabM.build (allocPubVec N >>= body)).Sat vals w ∧
      CircScoped (SlabM.build (allocPubVec N >>= body)) ∧
      (SlabM.build (allocPubVec N >>= body)).pubIoWords = List.range N := by
  have hv : ((allocPubVec N).run SlabSt.empty).1.words.map (·.idx) = List.range N := by
    show (allocRangeWords 0 N).map (·.idx) = _
    rw [allocRange_idx, List.range_eq_range']
  have hs1 : StScoped ((allocPubVec N).run SlabSt.empty).2 :=
    ⟨fun r hr => by simp [allocPubVec, SlabSt.empty] at hr,
     fun r hr => by simp [allocPubVec, SlabSt.empty] at hr⟩
  have hr1 : ((allocPubVec N).run SlabSt.empty).2.RowsSat fun i => vals.getD i 0#64 :=
    ⟨fun r hr => by simp [allocPubVec, SlabSt.empty] at hr,
     fun r hr => by simp [allocPubVec, SlabSt.empty] at hr⟩
  have hn1 : ((allocPubVec N).run SlabSt.empty).2.nextWord = N := by
    simp [allocPubVec, SlabSt.empty]
  have hp1 : ((allocPubVec N).run SlabSt.empty).2.pubIoRev.reverse = List.range N := by
    simpa [allocPubVec, SlabSt.empty, WVec.indices] using hv
  obtain ⟨hsc, w', ha, hrows, -⟩ := hb _ hv _ _ hs1 hr1 (by rw [hn1]; exact hpre)
  have hpub := hnp ((allocPubVec N).run SlabSt.empty).1 ((allocPubVec N).run SlabSt.empty).2
  have hnext := ((body ((allocPubVec N).run SlabSt.empty).1).lawful
    ((allocPubVec N).run SlabSt.empty).2).next_le
  rw [hn1] at ha hnext
  simp only [SlabM.build, SlabM.run_bind, SlabSt.toCircuit]
  rw [hpub, hp1]
  refine ⟨w', ⟨by simp [hlen], fun k hk hkw => ?_, fun r hr => ?_, fun r hr => ?_,
    fun rd hrd => ?_⟩, ⟨fun i hi => ?_, fun r hr i hi => ?_, fun r hr i hi => ?_, rfl, rfl⟩, rfl⟩
  · simp only [List.getElem_range]
    rw [ha k (by simpa using hkw)]
    show vals.getD k 0#64 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rfl
  · simp only [SlabCircuit.allAndRows, List.flatMap_nil, List.nil_append, List.mem_reverse] at hr
    exact hrows.1 r hr
  · exact hrows.2 r (List.mem_reverse.1 hr)
  · simp [SlabCircuit.allShoutReads] at hrd
  · exact Nat.lt_of_lt_of_le (List.mem_range.1 hi) hnext
  · exact hsc.1 r (List.mem_reverse.1 hr) i hi
  · exact hsc.2 r (List.mem_reverse.1 hr) i hi

/-- The expressions of a path all `Simple` over its atoms, and its conditions all `CondSimple`. -/
def PathSpec.Simple (P : PathSpec) : Bool :=
  P.conds.all (CondSimple P.atoms) && P.outs.all (SolanaLift.Path.Simple P.atoms)

/-- The public words of a path's circuit in `ρ`: the atoms' values, then the published outputs'. -/
def pathPub (P : PathSpec) (ρ : Env) : List (BitVec 64) :=
  (P.atoms ++ published P.outs).map fun e => (e.eval ρ).toBitVec

theorem pathPub_length (P : PathSpec) (ρ : Env) : (pathPub P ρ).length = P.size := by
  simp [pathPub, PathSpec.size]

/-- **Completeness of the lowering.** For a path the lowering accepts (`hok`) whose expressions
and conditions are `Simple` (`hs`; both computations), and every environment of the path's
version (`hver`) in which every condition of the path holds (`hconds`), the circuit
`lowerPath` builds has a satisfying witness whose public words are the atoms' values followed by
the published outputs' values; the circuit reads only its own words and publishes words
`0, …, P.size - 1`. -/
theorem lowerPath_complete (P : PathSpec) (hok : P.Ok = true) (hs : P.Simple = true) (ρ : Env)
    (hver : ρ.ver = P.ver) (hconds : ∀ c ∈ P.conds, c.holds ρ) :
    ∃ w, (SlabM.build (lowerPath P)).Sat (pathPub P ρ) w ∧
      CircScoped (SlabM.build (lowerPath P)) ∧
      (SlabM.build (lowerPath P)).pubIoWords = List.range P.size := by
  simp only [PathSpec.Ok, Bool.and_eq_true, List.all_eq_true] at hok
  simp only [PathSpec.Simple, Bool.and_eq_true, List.all_eq_true] at hs
  have hA : P.atoms.length + (published P.outs).length = P.size := rfl
  let os : List (E × Nat) := (published P.outs).zip ((List.range P.size).drop P.atoms.length)
  refine build_pub_complete P.size _ (fun _ => NoPub.bind (checkConds_noPub _ _ _) fun _ =>
      NoPub.bind (checkOuts_noPub _ _ _) fun _ => NoPub.pure _)
    (fun n w => InsOk ρ (atomIns P.atoms (List.range P.size)) n w ∧ OutsOk ρ os n w)
    (fun v hv => ?_) _ (pathPub_length P ρ) ?_
  · rw [hv]
    have hkeys : ∀ k ∈ P.atoms, k ∈ (atomIns P.atoms (List.range P.size)).map Prod.fst := by
      rw [atomIns, List.map_fst_zip (by simp; omega)]
      exact fun k hk => hk
    refine SlabComp.bindS (Q := fun i => ∀ k ∈ P.atoms, k ∈ i.map Prod.fst)
      (Mid := fun n w i => InsOk ρ i n w ∧ OutsOk ρ os n w)
      (((checkConds_comp P.ver ρ hver P.atoms _ P.conds hkeys fun c hc =>
        ⟨hok.1 c hc, hs.1 c hc, hconds c hc⟩).frame (stable_outsOk ρ os)).weaken
        fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩) fun ins hins => ?_
    refine SlabComp.bind' (checkOuts_comp P.ver ρ hver P.atoms ins os hins fun p hp => ?_)
      fun _ => SlabComp.pure' _ fun _ _ _ => trivial
    have hm := (List.mem_filter.1 (List.of_mem_zip hp).1).1
    exact ⟨hok.2 _ hm, hs.2 _ hm⟩
  · refine ⟨⟨fun e l hm => ?_, fun p hp => ?_⟩, fun p hp => ?_⟩
    · obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hm
      simp only [atomIns, List.length_zip, List.length_map, List.length_range] at hk
      simp only [atomIns, List.getElem_zip, List.getElem_map, List.getElem_range,
        Prod.mk.injEq] at hke
      obtain ⟨rfl, rfl⟩ := hke
      rw [eval_word, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
        rw [pathPub_length]; omega)]
      show ((P.atoms ++ published P.outs).map fun e => (e.eval ρ).toBitVec)[k]'(by simp; omega) = _
      rw [List.getElem_map, List.getElem_append_left (show k < P.atoms.length by omega)]
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      simp only [atomIns, List.length_zip, List.length_map, List.length_range] at hk
      simp only [atomIns, List.getElem_zip, List.getElem_map, List.getElem_range]
      exact LinLt.word (by omega)
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      simp only [os, List.length_zip, List.length_drop, List.length_range] at hj
      simp only [os, List.getElem_zip, List.getElem_drop, List.getElem_range]
      refine ⟨by omega, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [pathPub_length]; omega)]
      show ((P.atoms ++ published P.outs).map fun e => (e.eval ρ).toBitVec)[P.atoms.length + j]'(by simp; omega) = _
      rw [List.getElem_map, List.getElem_append_right (show P.atoms.length ≤ P.atoms.length + j by omega)]
      simp

/-- **The built path circuit has a witness whenever the path's conditions hold.** For the circuit
`pathCircuit?` built (`hc`) of a `Simple` path (`hs`; both computations `solana-lift-path`
evaluates) and every environment of its version (`hver`) in which its conditions hold
(`hconds`): a witness satisfies it with public words `pathPub P ρ`. -/
theorem pathCircuit_complete {P : PathSpec} {c : SlabCircuit} (hc : pathCircuit? P = some c)
    (hs : P.Simple = true) (ρ : Env) (hver : ρ.ver = P.ver) (hconds : ∀ cd ∈ P.conds, cd.holds ρ) :
    ∃ w, c.Sat (pathPub P ρ) w ∧ CircScoped c ∧ c.pubIoWords = List.range P.size := by
  unfold pathCircuit? at hc
  split at hc
  · rename_i hok
    cases hc
    exact lowerPath_complete P hok hs ρ hver hconds
  · cases hc

/-- A scoped circuit's satisfaction reads only its own words. -/
theorem sat_congr_scoped {c : SlabCircuit} (hc : CircScoped c) {pubIo : List (BitVec 64)}
    {w w' : Nat → BitVec 64} (hs : c.Sat pubIo w) (hw : ∀ k, k < c.numWords → w' k = w k) :
    c.Sat pubIo w' := by
  obtain ⟨hpub, hrd, hmul, hbl, hsr⟩ := hc
  obtain ⟨hlen, hio, hand, hm, _⟩ := hs
  refine ⟨hlen, fun k hk hkw => ?_, fun r hr => ?_, fun r hr => ?_, fun rd hrd' => ?_⟩
  · rw [hw _ (hpub _ (List.getElem_mem hkw))]; exact hio k hk hkw
  · have hr' : r ∈ c.andRows := by simpa [SlabCircuit.allAndRows, hbl] using hr
    exact (row_sat_congr fun i hi => (hw i (hrd r hr' i hi)).symm).1 (hand r hr)
  · exact (mul_sat_congr fun i hi => (hw i (hmul r hr i hi)).symm).1 (hm r hr)
  · simp [SlabCircuit.allShoutReads, hbl, hsr] at hrd'

/-- **The circuit's definitions compute a satisfying witness.** For the circuit `pathCircuit?`
built of a `Simple` path, definitions `ds` that `runOk` accepts from the atom words
`0, …, P.atoms.length - 1` (`hok`, a computation: `solana-lift-path` checks the order
`Circuit.schedule` finds), any environment of the path's version in which its conditions hold,
and any starting words whose atom words are the atoms' values in that environment (`hw0`):
running the definitions (`Circuit.run`, what `LoadedSlabCircuit::run` does with the `SLRN`
bytes) gives a witness that satisfies the circuit with public words `pathPub P ρ`. -/
theorem pathCircuit_run_sat {P : PathSpec} {c : SlabCircuit} (hc : pathCircuit? P = some c)
    (hs : P.Simple = true) (ds : List Dsig.Compiler.SlabCall.Def)
    (hok : (Dsig.Compiler.SlabCall.Circuit.mk c []).runOk (fun _ => none)
      (List.range P.atoms.length) ds = true)
    (ρ : Env) (hver : ρ.ver = P.ver) (hconds : ∀ cd ∈ P.conds, cd.holds ρ)
    (w0 : Nat → BitVec 64)
    (hw0 : ∀ k, k < P.atoms.length → w0 k = ((P.atoms.getD k (.k 0)).eval ρ).toBitVec) :
    c.Sat (pathPub P ρ) ((Dsig.Compiler.SlabCall.Circuit.mk c []).run (fun _ => none) ds w0) := by
  obtain ⟨w, hsat, hsc, hpw⟩ := pathCircuit_complete hc hs ρ hver hconds
  have hfn : Dsig.Compiler.SlabCall.FnOk (Dsig.Compiler.SlabCall.Circuit.mk c []) (fun _ => none) :=
    fun _ _ _ _ h => by cases h
  have hA : P.atoms.length ≤ P.size := by simp [PathSpec.size]
  refine sat_congr_scoped hsc hsat fun k hk =>
    Dsig.Compiler.SlabCall.Circuit.run_eq _ _ hfn _ ds hok (pathPub P ρ) w w0
      ((Dsig.Compiler.SlabCall.Circuit.sat_base c _ w).2 hsat) (fun i hi => ?_) k hk
  have hi' := List.mem_range.1 hi
  have hkw : i < c.pubIoWords.length := by rw [hpw, List.length_range]; omega
  have := hsat.2.1 i (by rw [pathPub_length]; omega) hkw
  simp only [hpw, List.getElem_range] at this
  rw [this, hw0 i hi']
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  show _ = ((P.atoms ++ published P.outs).map fun e => (e.eval ρ).toBitVec)[i]'(by simp; omega)
  rw [List.getElem_map, List.getElem_append_left hi']

end SolanaLift.Path
