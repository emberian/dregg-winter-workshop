import SolanaLift.Path.LowerPath
import Dsig.Compiler.SlabRun

/-!
# Completing a builder: every gadget of the lowering has a satisfying witness

`pathCircuit_sound` reads a satisfying witness of a path circuit back as a run of the path. The
converse, `pathCircuit_complete` (`SolanaLift.Path.LowerComplete`), is built from one judgment per
gadget, stated and proved here.

`SlabComp V m Pre Post`: from any state whose rows read only words below its next word
(`StScoped`) and, if `V`, hold under `w`, with `Pre` of that next word and `w`, the resulting state
is scoped, and some `w'` that agrees with `w` below the next word (`Agree`) has `Post` of the result
and, if `V`, makes every row and every multiplication row hold. `V` is the proposition that the
values are good: what a precondition asks of values it asks if `V`. At `True` the judgment
completes a builder; at `False` it says that whatever the builder is given, it reads only words that
were committed (`pathCircuit_scoped`), by the same proof. A gadget that commits words
sets each to the value its defining row gives: the carries of a sum (`carryWord`,
`carryRow_holds`), an AND, the halves of a product (`mulL_comp`), and the quotient and remainder
of a division (`divW_comp`, the advice `Dsig.Compiler.SlabCall.Def.div` computes); a product by a
constant is carry rows (`mulOpW_comp`). The rows that
check rather than define (the carry's top bit, an equality) hold because their precondition says
the checked fact is true, or, inside an expression, because the gadget's own words make it true
for every input (`divW`'s `hi = 0`, `r < d`). What a completed builder's outputs evaluate to is not
proved again: `SlabComp.andSound` reads it off the soundness lemma of the same builder, which
applies to the completed witness because its rows hold.

Every gadget an expression lowers to (`compileE`'s operations, byte assembly, byte selects,
`endian` conversions, both widths) is completed for every value of its operands; the conditions
(`jcc64W_comp`) for the values that make them hold.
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

/-- A form whose terms read only words that `l`'s terms read is scoped as `l` is. -/
theorem LinLt.of_terms {n : Nat} {l l' : SlabLin} (h : LinLt n l)
    (ht : ∀ t ∈ l'.terms, ∃ t0 ∈ l.terms, t0.1 = t.1) : LinLt n l' := by
  intro i hi
  simp only [linWords, List.mem_map] at hi
  obtain ⟨t, htm, rfl⟩ := hi
  obtain ⟨t0, h0, he⟩ := ht t htm
  exact he ▸ h t0.1 (List.mem_map.2 ⟨t0, h0, rfl⟩)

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

/-- `m` can be completed, if `V` (module docs). -/
def SlabComp (V : Prop) {α : Type} (m : SlabM α) (Pre : Nat → (Nat → BitVec 64) → Prop)
    (Post : Nat → (Nat → BitVec 64) → α → Prop) : Prop :=
  ∀ s w, StScoped s → (V → s.RowsSat w) → Pre s.nextWord w →
    StScoped (m.run s).2 ∧ ∃ w', Agree s.nextWord w w' ∧ (V → (m.run s).2.RowsSat w') ∧
      Post (m.run s).2.nextWord w' (m.run s).1

variable {V : Prop}

/-- A fact about the words below `n` that later words do not change. -/
def Stable (F : Nat → (Nat → BitVec 64) → Prop) : Prop :=
  ∀ n n' w w', n ≤ n' → Agree n w w' → F n w → F n' w'

theorem SlabComp.pure' {α : Type} (a : α) {Pre : Nat → (Nat → BitVec 64) → Prop}
    {Post : Nat → (Nat → BitVec 64) → α → Prop} (h : ∀ n w, Pre n w → Post n w a) :
    SlabComp V (Pure.pure a : SlabM α) Pre Post :=
  fun _ w hs hr hp => ⟨hs, w, Agree.refl _ w, hr, h _ _ hp⟩

/-- Sequencing, with a fact `Q` of the first result that does not depend on the witness. -/
theorem SlabComp.bindS {α β : Type} {m : SlabM α} {k : α → SlabM β}
    {Pre : Nat → (Nat → BitVec 64) → Prop} {Q : α → Prop}
    {Mid : Nat → (Nat → BitVec 64) → α → Prop} {Post : Nat → (Nat → BitVec 64) → β → Prop}
    (hm : SlabComp V m Pre (fun n w a => Q a ∧ Mid n w a))
    (hk : ∀ a, Q a → SlabComp V (k a) (fun n w => Mid n w a) Post) :
    SlabComp V (m >>= k) Pre Post := by
  intro s w hs hr hp
  obtain ⟨hs1, w1, ha1, hr1, hq, hm1⟩ := hm s w hs hr hp
  obtain ⟨hs2, w2, ha2, hr2, hk2⟩ := hk _ hq _ w1 hs1 hr1 hm1
  simp only [SlabM.run_bind]
  exact ⟨hs2, w2, ha1.trans ha2 (m.lawful s).next_le, hr2, hk2⟩

theorem SlabComp.bind' {α β : Type} {m : SlabM α} {k : α → SlabM β}
    {Pre : Nat → (Nat → BitVec 64) → Prop}
    {Mid : Nat → (Nat → BitVec 64) → α → Prop} {Post : Nat → (Nat → BitVec 64) → β → Prop}
    (hm : SlabComp V m Pre Mid) (hk : ∀ a, SlabComp V (k a) (fun n w => Mid n w a) Post) :
    SlabComp V (m >>= k) Pre Post :=
  SlabComp.bindS (Q := fun _ => True) (fun s w hs hr hp => by
    obtain ⟨h1, w', h2, h3, h4⟩ := hm s w hs hr hp
    exact ⟨h1, w', h2, h3, trivial, h4⟩) fun a _ => hk a

theorem SlabComp.weaken {α : Type} {m : SlabM α} {Pre : Nat → (Nat → BitVec 64) → Prop}
    {Post Post' : Nat → (Nat → BitVec 64) → α → Prop} (h : SlabComp V m Pre Post)
    (himp : ∀ n w a, Post n w a → Post' n w a) : SlabComp V m Pre Post' := by
  intro s w hs hr hp
  obtain ⟨h1, w', h2, h3, h4⟩ := h s w hs hr hp
  exact ⟨h1, w', h2, h3, himp _ _ _ h4⟩

theorem SlabComp.pre {α : Type} {m : SlabM α} {Pre Pre' : Nat → (Nat → BitVec 64) → Prop}
    {Post : Nat → (Nat → BitVec 64) → α → Prop} (h : SlabComp V m Pre Post)
    (himp : ∀ n w, Pre' n w → Pre n w) : SlabComp V m Pre' Post :=
  fun s w hs hr hp => h s w hs hr (himp _ _ hp)

/-- A stable fact holds through any completed builder. -/
theorem SlabComp.frame {α : Type} {m : SlabM α} {Pre : Nat → (Nat → BitVec 64) → Prop}
    {Post : Nat → (Nat → BitVec 64) → α → Prop} {F : Nat → (Nat → BitVec 64) → Prop}
    (h : SlabComp V m Pre Post) (hF : Stable F) :
    SlabComp V m (fun n w => Pre n w ∧ F n w) (fun n w a => Post n w a ∧ F n w) := by
  intro s w hs hr ⟨hp, hf⟩
  obtain ⟨h1, w', h2, h3, h4⟩ := h s w hs hr hp
  exact ⟨h1, w', h2, h3, h4, hF _ _ _ _ (m.lawful s).next_le h2 hf⟩

/-- What the soundness lemma of the builder says of its result holds of the completed witness, if
`V`: its rows hold. `F` (stable) carries the soundness lemma's hypotheses to that witness. -/
theorem SlabComp.andSound {α : Type} {m : SlabM α} {Pre : Nat → (Nat → BitVec 64) → Prop}
    {Post : Nat → (Nat → BitVec 64) → α → Prop} {F : Nat → (Nat → BitVec 64) → Prop}
    {P : (Nat → BitVec 64) → α → Prop}
    (hm : SlabComp V m Pre Post) (hF : Stable F) (hs : V → ∀ n w, F n w → SlabSound w m (P w)) :
    SlabComp V m (fun n w => Pre n w ∧ F n w) (fun n w a => Post n w a ∧ (V → P w a)) := by
  intro s w hsc hr ⟨hp, hf⟩
  obtain ⟨hs1, w1, ha, hr1, hq⟩ := hm s w hsc hr hp
  exact ⟨hs1, w1, ha, hr1, hq,
    fun v => (hs v _ w1 (hF _ _ _ _ (m.lawful s).next_le ha hf)).hold s (hr1 v)⟩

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
    (hrows : ∀ n w, Pre n w → V → ∀ r ∈ rows n, r.Sat (upd w n (val w)))
    (hpost : ∀ n w, Pre n w → Post (n + 1) (upd w n (val w)) (ret n)) :
    SlabComp V m Pre Post := by
  intro s w hs hr hp
  rw [hm s]
  have ha := agree_upd s.nextWord w (val w)
  have hr' := fun v => rowsSat_agree hs ha (hr v)
  refine ⟨⟨fun r hr1 i hi => ?_, fun r hr1 i hi => Nat.lt_succ_of_lt (hs.2 r hr1 i hi)⟩,
    upd w s.nextWord (val w), ha, fun v => ⟨fun r hr1 => ?_, (hr' v).2⟩, hpost _ _ hp⟩
  · rcases List.mem_append.1 hr1 with h | h
    · exact hscope _ _ hp r (List.mem_reverse.1 h) i hi
    · exact Nat.lt_succ_of_lt (hs.1 r h i hi)
  · rcases List.mem_append.1 hr1 with h | h
    · exact hrows _ _ hp v r (List.mem_reverse.1 h)
    · exact (hr' v).1 r h

/-- One row that holds of the words below the next one. -/
theorem SlabComp.row (r : SlabAndRow) {Pre : Nat → (Nat → BitVec 64) → Prop}
    {Post : Nat → (Nat → BitVec 64) → Unit → Prop}
    (hscope : ∀ n w, Pre n w → ∀ i ∈ rowWords r, i < n) (hsat : ∀ n w, Pre n w → V → r.Sat w)
    (hpost : ∀ n w, Pre n w → Post n w ()) : SlabComp V (emitRow r) Pre Post := by
  intro s w hs hr hp
  refine ⟨⟨fun r' hr' i hi => ?_, hs.2⟩, w, Agree.refl _ w, fun v => ⟨fun r' hr' => ?_, (hr v).2⟩, hpost _ _ hp⟩
  · rcases List.mem_cons.1 hr' with rfl | h
    · exact hscope _ _ hp i hi
    · exact hs.1 r' h i hi
  · rcases List.mem_cons.1 hr' with rfl | h
    · exact hsat _ _ hp v
    · exact (hr v).1 r' h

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
    SlabComp V (addL a b cin) (fun n _ => LinLt n a ∧ LinLt n b ∧ LinLt n cin)
      (fun n _ r => LinLt n r.1) :=
  SlabComp.alloc (fun c => [carryRow a b cin c]) (fun c => ((a.xor b).xor ((sl1 c).xor cin), c))
    (fun _ => rfl) (fun w => carryWord (a.eval w) (b.eval w) ((cin.eval w).getLsbD 0))
    (fun n _ h r hr => by
      rw [List.mem_singleton.1 hr]; exact carryRow_lt h.1 h.2.1 h.2.2)
    (fun n w h _ r hr => by
      rw [List.mem_singleton.1 hr]; exact carryRow_upd w h.1 h.2.1 h.2.2 hci)
    (fun n _ h => ((h.1.mono (by omega)).xor (h.2.1.mono (by omega))).xor
      ((LinLt.shift _ (Nat.lt_succ_self n)).xor (h.2.2.mono (by omega))))

theorem add64_comp (a b : SlabLin) :
    SlabComp V (add64 a b) (fun n _ => LinLt n a ∧ LinLt n b) (fun n _ r => LinLt n r) :=
  ((addL_comp a b SlabLin.zero zero_cin).pre fun n _ h => ⟨h.1, h.2, LinLt.zero n⟩).bind'
    fun _ => SlabComp.pure' _ fun _ _ h => h

theorem sub64_comp (a b : SlabLin) :
    SlabComp V (sub64 a b) (fun n _ => LinLt n a ∧ LinLt n b) (fun n _ r => LinLt n r) :=
  ((addL_comp a b.not (SlabLin.const 1#64) one_cin).pre
    fun n _ h => ⟨h.1, h.2.not, LinLt.const n _⟩).bind' fun _ => SlabComp.pure' _ fun _ _ h => h

theorem andL_comp (a b : SlabLin) :
    SlabComp V (andL a b) (fun n _ => LinLt n a ∧ LinLt n b) (fun n _ r => LinLt n r) := by
  unfold andL
  split
  · rename_i l hl
    exact SlabComp.pure' _ fun n _ h => LinLt.of_terms (l := ⟨0#64, a.terms ++ b.terms⟩)
      (fun i hi => by
        simp only [linWords, List.map_append, List.mem_append] at hi
        rcases hi with hi | hi
        · exact h.1 i hi
        · exact h.2 i hi) (andConstForm?_terms hl)
  exact SlabComp.alloc (fun v => [⟨a, b, SlabLin.word v⟩]) (fun v => SlabLin.word v) (fun _ => rfl)
    (fun w => a.eval w &&& b.eval w)
    (fun n _ h r hr => by
      rw [List.mem_singleton.1 hr]
      exact rowWords_lt (h.1.mono (by omega)) (h.2.mono (by omega)) (LinLt.word (by omega)))
    (fun n w h _ r hr => by
      rw [List.mem_singleton.1 hr]
      have hag := agree_upd n w (a.eval w &&& b.eval w)
      show (a.eval _ &&& b.eval _) ^^^ (SlabLin.word n).eval _ = 0#64
      rw [h.1.eval_eq hag, h.2.eval_eq hag, eval_word]
      simp [upd])
    (fun n _ _ => LinLt.word (by omega))

/-- `x ≠ 0`: the carry out of `x + (2^64 - 1)` is set. -/
theorem assertNonZeroL_comp (l : SlabLin) :
    SlabComp V (assertNonZeroL l) (fun n w => LinLt n l ∧ (V → l.eval w ≠ 0#64)) (fun _ _ _ => True) :=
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
    (fun n w h hv r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact carryRow_upd w h.1 (LinLt.const n _) (LinLt.zero n) zero_cin
      · apply topBitRow_holds
        apply BitVec.eq_of_toNat_eq
        simp only [upd, ↓reduceIte]
        rw [carryWord_top, eval_const, eval_zero, BitVec.toNat_allOnes]
        have : (l.eval w).toNat ≠ 0 := fun h0 => h.2 hv (BitVec.eq_of_toNat_eq h0)
        have : 2 ^ 64 ≤ (l.eval w).toNat + (2 ^ 64 - 1) + ((0#64).getLsbD 0).toNat := by
          simp; omega
        rw [ite_eq_left_iff.2 fun h => absurd this h]; rfl)
    (fun _ _ _ => trivial)

/-- `(x < y) = lt`: the carry out of `x + ¬y + 1` is clear exactly when `x < y`. -/
theorem assertLtL_comp (x y : SlabLin) (lt : Bool) :
    SlabComp V (assertLtL x y lt)
      (fun n w => LinLt n x ∧ LinLt n y ∧ (V → decide ((x.eval w).toNat < (y.eval w).toNat) = lt))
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
    (fun n w h hv r hr => by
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
        have hl := h.2.2 hv
        cases lt
        · have : ¬ (x.eval w).toNat < (y.eval w).toNat := by simpa using hl
          have : 2 ^ 64 ≤ (x.eval w).toNat + (2 ^ 64 - 1 - (y.eval w).toNat) + 1 := by omega
          simp [this]
        · have : (x.eval w).toNat < (y.eval w).toNat := by simpa using hl
          have : ¬ 2 ^ 64 ≤ (x.eval w).toNat + (2 ^ 64 - 1 - (y.eval w).toNat) + 1 := by omega
          simp [this])
    (fun _ _ _ => trivial)

theorem assertEqL_comp (x y : SlabLin) (eq : Bool) :
    SlabComp V (assertEqL x y eq)
      (fun n w => LinLt n x ∧ LinLt n y ∧ (V → decide (x.eval w = y.eval w) = eq))
      (fun _ _ _ => True) := by
  unfold assertEqL
  cases eq
  · refine (assertNonZeroL_comp _).pre fun n w h => ⟨h.1.xor h.2.1, ?_⟩
    rw [eval_xor]
    intro hv hz
    have := h.2.2 hv
    simp only [decide_eq_false_iff_not] at this
    exact this (BitVec.xor_eq_zero_iff.1 hz)
  · exact SlabComp.row _ (fun n _ h => rowWords_lt (LinLt.zero _) (LinLt.zero _) (h.1.xor h.2.1))
      (fun n w h hv => (eqLin_sat_iff w x y).2 (by simpa using h.2.2 hv)) fun _ _ _ => trivial

theorem assertAndL_comp (x y : SlabLin) (nz : Bool) :
    SlabComp V (assertAndL x y nz)
      (fun n w => LinLt n x ∧ LinLt n y ∧ (V → decide (x.eval w &&& y.eval w ≠ 0#64) = nz))
      (fun _ _ _ => True) := by
  unfold assertAndL
  cases nz
  · exact SlabComp.row _ (fun n _ h => rowWords_lt h.1 h.2.1 (LinLt.zero _))
      (fun n w h hv => (andZero_sat_iff w x y).2 (by simpa using h.2.2 hv)) fun _ _ _ => trivial
  · have h1 := ((andL_comp (V := V) x y).andSound (F := fun _ _ => True) stable_true
        (fun _ _ w _ => andL_sound w x y)).frame (stable_lin2 x y fun a b => V → a &&& b ≠ 0#64)
    refine SlabComp.bind' (h1.pre fun n w h => ⟨⟨⟨h.1, h.2.1⟩, trivial⟩, h.1, h.2.1,
      fun hv => by simpa using h.2.2 hv⟩) fun v => ?_
    exact (assertNonZeroL_comp v).pre fun n w h => ⟨h.1.1, fun hv => by rw [h.1.2 hv]; exact h.2.2.2 hv⟩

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
    (ht : V → evalJcc64 c a b = t) :
    SlabComp V (jcc64W c x y t)
      (fun n w => LinLt n x ∧ LinLt n y ∧ (V → x.eval w = a.toBitVec) ∧ (V → y.eval w = b.toBitVec))
      (fun _ _ _ => True) := by
  have hab : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt
  have hba : b < a ↔ b.toNat < a.toNat := UInt64.lt_iff_toNat_lt
  cases c with
  | eq =>
    refine (assertEqL_comp x y t).pre fun n w h => ⟨h.1, h.2.1, fun hv => ?_⟩
    have ht := ht hv
    rw [h.2.2.1 hv, h.2.2.2 hv, ← beq_dec]; exact ht
  | ne =>
    refine (assertEqL_comp x y _).pre fun n w h => ⟨h.1, h.2.1, fun hv => ?_⟩
    have ht := ht hv
    simp only [evalJcc64, bne_eq_not_beq] at ht
    rw [h.2.2.1 hv, h.2.2.2 hv, ← beq_dec, ← ht, Bool.not_not]
  | lt =>
    refine (assertLtL_comp x y t).pre fun n w h => ⟨h.1, h.2.1, fun hv => ?_⟩
    have ht := ht hv
    simp only [evalJcc64] at ht
    rw [h.2.2.1 hv, h.2.2.2 hv, toNat_bv, toNat_bv]; exact dec_of ht hab
  | ge =>
    refine (assertLtL_comp x y _).pre fun n w h => ⟨h.1, h.2.1, fun hv => ?_⟩
    have ht := ht hv
    simp only [evalJcc64] at ht
    rw [h.2.2.1 hv, h.2.2.2 hv, toNat_bv, toNat_bv]
    exact dec_of_not ht (by rw [GE.ge, UInt64.not_le]; exact hab.symm)
  | gt =>
    refine (assertLtL_comp y x t).pre fun n w h => ⟨h.2.1, h.1, fun hv => ?_⟩
    have ht := ht hv
    simp only [evalJcc64] at ht
    rw [h.2.2.1 hv, h.2.2.2 hv, toNat_bv, toNat_bv]; exact dec_of ht hba
  | le =>
    refine (assertLtL_comp y x _).pre fun n w h => ⟨h.2.1, h.1, fun hv => ?_⟩
    have ht := ht hv
    simp only [evalJcc64] at ht
    rw [h.2.2.1 hv, h.2.2.2 hv, toNat_bv, toNat_bv]
    exact dec_of_not ht (by rw [UInt64.not_le]; exact hba.symm)
  | slt =>
    refine (assertLtL_comp _ _ t).pre fun n w h => ⟨h.1.flip, h.2.1.flip, fun hv => ?_⟩
    have ht := ht hv
    simp only [evalJcc64] at ht
    rw [eval_flipL, eval_flipL, h.2.2.1 hv, h.2.2.2 hv]; exact dec_of ht (ilt a b)
  | sge =>
    refine (assertLtL_comp _ _ _).pre fun n w h => ⟨h.1.flip, h.2.1.flip, fun hv => ?_⟩
    have ht := ht hv
    simp only [evalJcc64] at ht
    rw [eval_flipL, eval_flipL, h.2.2.1 hv, h.2.2.2 hv]
    exact dec_of_not ht (by rw [GE.ge, ile b a, Decidable.not_not])
  | sgt =>
    refine (assertLtL_comp _ _ t).pre fun n w h => ⟨h.2.1.flip, h.1.flip, fun hv => ?_⟩
    have ht := ht hv
    simp only [evalJcc64] at ht
    rw [eval_flipL, eval_flipL, h.2.2.1 hv, h.2.2.2 hv]; exact dec_of ht (ilt b a)
  | sle =>
    refine (assertLtL_comp _ _ _).pre fun n w h => ⟨h.2.1.flip, h.1.flip, fun hv => ?_⟩
    have ht := ht hv
    simp only [evalJcc64] at ht
    rw [eval_flipL, eval_flipL, h.2.2.1 hv, h.2.2.2 hv]
    exact dec_of_not ht (by rw [ile a b, Decidable.not_not])
  | set =>
    refine (assertAndL_comp x y t).pre fun n w h => ⟨h.1, h.2.1, fun hv => ?_⟩
    have ht := ht hv
    simp only [evalJcc64] at ht
    rw [h.2.2.1 hv, h.2.2.2 hv, ← UInt64.toBitVec_and, ← bne0]; exact ht


theorem stable_linLt (l : SlabLin) : Stable (fun n _ => LinLt n l) :=
  fun _ _ _ _ hn _ h => h.mono hn

theorem eqLin_words {n : Nat} {l r : SlabLin} (hl : LinLt n l) (hr : LinLt n r) :
    ∀ i ∈ rowWords (SlabAndRow.eqLin l r), i < n :=
  rowWords_lt (LinLt.zero n) (LinLt.zero n) (hl.xor hr)

/-! ## A builder that commits a block of words -/

/-- A builder that commits `K` words from the next one and emits `rows` and `muls` over them: the
witness `ext n w` (which agrees with `w` below `n`) completes it when its rows hold of it. -/
theorem SlabComp.block {β : Type} {m : SlabM β} (K : Nat) (rows : Nat → List SlabAndRow)
    (muls : Nat → List SlabMul64Row) (ret : Nat → β)
    (hm : ∀ s : SlabSt, m.run s = (ret s.nextWord,
      { s with nextWord := s.nextWord + K, rowsRev := rows s.nextWord ++ s.rowsRev,
               mulRowsRev := muls s.nextWord ++ s.mulRowsRev }))
    (ext : Nat → (Nat → BitVec 64) → Nat → BitVec 64)
    {Pre : Nat → (Nat → BitVec 64) → Prop} {Post : Nat → (Nat → BitVec 64) → β → Prop}
    (hag : ∀ n w, Pre n w → Agree n w (ext n w))
    (hscope : ∀ n w, Pre n w → (∀ r ∈ rows n, ∀ i ∈ rowWords r, i < n + K) ∧
      ∀ r ∈ muls n, ∀ i ∈ mulWords r, i < n + K)
    (hrows : ∀ n w, Pre n w → (∀ r ∈ rows n, r.Sat (ext n w)) ∧ ∀ r ∈ muls n, r.Sat (ext n w))
    (hpost : ∀ n w, Pre n w → Post (n + K) (ext n w) (ret n)) :
    SlabComp V m Pre Post := by
  intro s w hs hr hp
  rw [hm s]
  have ha := hag _ _ hp
  have hr' := fun v => rowsSat_agree hs ha (hr v)
  obtain ⟨hsr, hsm⟩ := hscope _ _ hp
  obtain ⟨hrr, hrm⟩ := hrows _ _ hp
  refine ⟨⟨fun r h i hi => ?_, fun r h i hi => ?_⟩, ext s.nextWord w, ha,
    fun v => ⟨fun r h => ?_, fun r h => ?_⟩, hpost _ _ hp⟩
  · rcases List.mem_append.1 h with h | h
    · exact hsr r h i hi
    · exact Nat.lt_of_lt_of_le (hs.1 r h i hi) (Nat.le_add_right _ _)
  · rcases List.mem_append.1 h with h | h
    · exact hsm r h i hi
    · exact Nat.lt_of_lt_of_le (hs.2 r h i hi) (Nat.le_add_right _ _)
  · rcases List.mem_append.1 h with h | h
    · exact hrr r h
    · exact (hr' v).1 r h
  · rcases List.mem_append.1 h with h | h
    · exact hrm r h
    · exact (hr' v).2 r h

theorem upd_lt {n : Nat} {w : Nat → BitVec 64} {k : Nat} {v : BitVec 64} (h : n ≤ k) :
    Agree n w (upd w k v) := fun i hi => by simp [upd, show i ≠ k by omega]

theorem upd_self (w : Nat → BitVec 64) (k : Nat) (v : BitVec 64) : upd w k v k = v := by
  simp [upd]

theorem upd_ne (w : Nat → BitVec 64) {i k : Nat} (v : BitVec 64) (h : i ≠ k) : upd w k v i = w i := by
  simp [upd, h]

/-! ## Committing a form as a word -/

theorem matWordW_comp (l : SlabLin) :
    SlabComp V (asWordW.matWordW l) (fun n _ => LinLt n l) (fun n _ i => i < n) :=
  SlabComp.alloc (fun x => [SlabAndRow.eqLin (SlabLin.word x) l]) (fun x => x) (fun _ => rfl)
    (fun w => l.eval w)
    (fun n _ h r hr => by
      rw [List.mem_singleton.1 hr]; exact eqLin_words (LinLt.word (by omega)) (h.mono (by omega)))
    (fun n w h _ r hr => by
      rw [List.mem_singleton.1 hr, eqLin_sat_iff, eval_word, upd_self, h.eval_eq (agree_upd n w _)])
    (fun n _ _ => by omega)

theorem asWordW_comp (l : SlabLin) :
    SlabComp V (asWordW l) (fun n _ => LinLt n l) (fun n _ i => i < n) := by
  unfold asWordW
  split
  · rename_i c i
    split
    · exact SlabComp.pure' _ fun n _ h => h i (by simp [linWords])
    · exact matWordW_comp _
  · exact matWordW_comp _

theorem LinLt.shiftBy {n : Nat} {l : SlabLin} (op : SlabShiftOp) (h : LinLt n l) :
    LinLt n (shiftBy op l) := by
  intro i hi
  simp only [linWords, SolanaLift.Path.shiftBy, List.map_map, List.mem_map, Function.comp_def] at hi
  obtain ⟨t, ht, rfl⟩ := hi
  exact h t.1 (List.mem_map.2 ⟨t, ht, rfl⟩)

theorem shiftW_comp (op : SlabShiftOp) (l : SlabLin) :
    SlabComp V (shiftW op l) (fun n _ => LinLt n l) (fun n _ r => LinLt n r) := by
  unfold shiftW
  split
  · exact SlabComp.pure' _ fun _ _ h => h.shiftBy op
  · split
    · rename_i l' hl'
      exact SlabComp.pure' _ fun _ _ h => h.of_terms (SlabLin.shift?_terms hl')
    · exact SlabComp.bind' (asWordW_comp l) fun i =>
        SlabComp.pure' _ fun _ _ h => LinLt.shift op h

theorem orL_comp (a b : SlabLin) :
    SlabComp V (orL a b) (fun n _ => LinLt n a ∧ LinLt n b) (fun n _ r => LinLt n r) :=
  SlabComp.bind' (((andL_comp a b).frame (Stable.and (stable_linLt a) (stable_linLt b))).pre
    fun _ _ h => ⟨h, h⟩)
    fun v => SlabComp.pure' _ fun _ _ h => (h.2.1.xor h.2.2).xor h.1

/-! ## Products -/

theorem mulL_comp (a b : SlabLin) :
    SlabComp V (mulL a b) (fun n _ => LinLt n a ∧ LinLt n b)
      (fun n _ r => LinLt n r.1 ∧ LinLt n r.2) := by
  unfold mulL
  refine SlabComp.bind' (((asWordW_comp a).frame (stable_linLt b)).pre fun _ _ h => h) fun i => ?_
  refine SlabComp.bind' (((asWordW_comp b).frame (fun n n' _ _ hn _ (h : i < n) =>
    (Nat.lt_of_lt_of_le h hn : i < n'))).pre fun _ _ h => ⟨h.2, h.1⟩) fun j => ?_
  refine SlabComp.block 2 (fun _ => []) (fun k => [⟨SlabLin.word i, SlabLin.word j,
      SlabLin.word k, SlabLin.word (k + 1)⟩]) (fun k => (SlabLin.word k, SlabLin.word (k + 1)))
    (fun _ => rfl)
    (fun k w => upd (upd w k (BitVec.ofNat 64 ((w i).toNat * (w j).toNat)))
      (k + 1) (BitVec.ofNat 64 ((w i).toNat * (w j).toNat / 2 ^ 64)))
    (fun k w _ => (upd_lt (Nat.le_refl k)).trans (upd_lt (Nat.le_succ k)) (Nat.le_refl k))
    (fun k w h => ⟨fun r hr => by simp at hr, fun r hr i' hi' => by
      rw [List.mem_singleton.1 hr] at hi'
      simp only [mulWords, linWords, SlabLin.word, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi'
      omega⟩)
    (fun k w h => ⟨fun r hr => by simp at hr, fun r hr => ?_⟩)
    (fun k w _ => ⟨LinLt.word (by omega), LinLt.word (by omega)⟩)
  rw [List.mem_singleton.1 hr]
  have hi : i < k := h.2
  have hj : j < k := h.1
  simp only [SlabMul64Row.Sat, eval_word, upd_self,
    upd_ne _ _ (show k ≠ k + 1 by omega), upd_ne _ _ (show i ≠ k + 1 by omega),
    upd_ne _ _ (show i ≠ k by omega), upd_ne _ _ (show j ≠ k + 1 by omega),
    upd_ne _ _ (show j ≠ k by omega), BitVec.toNat_ofNat]
  have hlt : (w i).toNat * (w j).toNat / 2 ^ 64 < 2 ^ 64 := by
    have := (w i).isLt; have := (w j).isLt
    exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt (by assumption) (by assumption))
  rw [Nat.mod_eq_of_lt hlt]
  omega

/-! ## Products by a constant -/

theorem bareW_comp (x : SlabLin) :
    SlabComp V (bareW x) (fun n _ => LinLt n x) (fun n _ r => LinLt n r) := by
  unfold bareW
  split
  · exact SlabComp.pure' _ fun _ _ h => h
  · exact SlabComp.bind' (asWordW_comp x) fun _ => SlabComp.pure' _ fun _ _ h => LinLt.word h

theorem shlW_comp (s : Nat) (x : SlabLin) :
    SlabComp V (shlW s x) (fun n _ => LinLt n x) (fun n _ r => LinLt n r) := by
  unfold shlW
  split
  · exact SlabComp.pure' _ fun _ _ h => h
  · exact shiftW_comp _ x

theorem addSubW_comp (p : Bool) (acc t : SlabLin) :
    SlabComp V (addSubW p acc t) (fun n _ => LinLt n acc ∧ LinLt n t) (fun n _ r => LinLt n r) := by
  unfold addSubW
  split
  · exact add64_comp acc t
  · exact sub64_comp acc t

theorem signW_comp (p : Bool) (t : SlabLin) :
    SlabComp V (signW p t) (fun n _ => LinLt n t) (fun n _ r => LinLt n r) := by
  unfold signW
  split
  · exact SlabComp.pure' _ fun _ _ h => h
  · exact (sub64_comp SlabLin.zero t).pre fun n _ h => ⟨LinLt.zero n, h⟩

theorem accDigits_comp (x : SlabLin) :
    ∀ (acc : SlabLin) (ds : List (Nat × Bool)),
    SlabComp V (accDigits x acc ds) (fun n _ => LinLt n x ∧ LinLt n acc) (fun n _ r => LinLt n r)
  | acc, [] => SlabComp.pure' _ fun _ _ h => h.2
  | acc, (s, p) :: ds => by
    unfold accDigits
    refine SlabComp.bind' (((shlW_comp s x).frame ((stable_linLt x).and (stable_linLt acc))).pre
      fun _ _ h => ⟨h.1, h⟩) fun t => ?_
    refine SlabComp.bind' (((addSubW_comp p acc t).frame (stable_linLt x)).pre
      fun _ _ h => ⟨⟨h.2.2, h.1⟩, h.2.1⟩) fun a => ?_
    exact (accDigits_comp x a ds).pre fun _ _ h => ⟨h.2, h.1⟩

theorem sumDigits_comp (x : SlabLin) :
    ∀ (ds : List (Nat × Bool)),
    SlabComp V (sumDigits x ds) (fun n _ => LinLt n x) (fun n _ r => LinLt n r)
  | [] => SlabComp.pure' _ fun n _ _ => LinLt.zero n
  | (s, p) :: ds => by
    unfold sumDigits
    refine SlabComp.bind' (((shlW_comp s x).frame (stable_linLt x)).pre fun _ _ h => ⟨h, h⟩)
      fun t => ?_
    refine SlabComp.bind' (((signW_comp p t).frame (stable_linLt x)).pre fun _ _ h => h)
      fun a => ?_
    exact (accDigits_comp x a ds).pre fun _ _ h => ⟨h.2, h.1⟩

theorem mulDigitsW_comp (x : SlabLin) (ds : List (Nat × Bool)) :
    SlabComp V (mulDigitsW x ds) (fun n _ => LinLt n x) (fun n _ r => LinLt n r) := by
  unfold mulDigitsW
  refine SlabComp.bind' ?_ fun b => sumDigits_comp b ds
  unfold baseW
  split
  · exact bareW_comp x
  · exact SlabComp.pure' _ fun _ _ h => h

/-- A product `mulOpW` lowers is completed for every value of its operands. -/
theorem mulOpW_comp (n : Nat) (x y : SlabLin) (ak bk : Option UInt64) :
    SlabComp V (mulOpW n x y ak bk) (fun n _ => LinLt n x ∧ LinLt n y) (fun n _ r => LinLt n r) := by
  unfold mulOpW
  split
  · exact (mulDigitsW_comp x _).pre fun _ _ h => h.1
  · exact (mulDigitsW_comp y _).pre fun _ _ h => h.2
  · exact SlabComp.bind' (mulL_comp x y) fun _ => SlabComp.pure' _ fun _ _ h => h.1

/-! ## Division -/

section Div
open Dsig.Compiler.SlabDiv

/-- The rows `divW n d` emits from word `k`, newest first. -/
def divRows (n d k : Nat) : List SlabAndRow :=
  [⟨sr63 (k + 7), (topMask k).not, SlabLin.zero⟩,
   carryRow (SlabLin.word (k + 3)) (SlabLin.word d).not (SlabLin.const 1#64) (k + 7),
   topBitRow .always (k + 6) 0#64,
   SlabAndRow.eqLin (((SlabLin.word (k + 4)).xor (SlabLin.word (k + 3))).xor (sl1 (k + 6)))
     (SlabLin.word (k + 1)),
   carryRow (SlabLin.word (k + 4)) (SlabLin.word (k + 3)) SlabLin.zero (k + 6),
   SlabAndRow.eqLin (SlabLin.word (k + 5)) SlabLin.zero,
   ⟨SlabLin.word (k + 2), topMask k, SlabLin.zero⟩,
   ⟨SlabLin.word n, (topMask k).not, SlabLin.word (k + 1)⟩,
   carryRow (SlabLin.word d).not SlabLin.zero (SlabLin.const 1#64) k]

/-- The multiplication row of `divW n d` from word `k`. -/
def divMul (d k : Nat) : SlabMul64Row :=
  ⟨SlabLin.word (k + 2), SlabLin.word d, SlabLin.word (k + 4), SlabLin.word (k + 5)⟩

theorem divW_run_eq (n d : Nat) (s : SlabSt) : (divW n d).run s =
    ((s.nextWord + 2, s.nextWord + 3),
      { s with nextWord := s.nextWord + 8, rowsRev := divRows n d s.nextWord ++ s.rowsRev,
               mulRowsRev := [divMul d s.nextWord] ++ s.mulRowsRev }) := rfl

/-- The values `divW n d` gives its eight words from word `k`, from `w n` and `w d`. -/
def divVals (N D : BitVec 64) : List (BitVec 64) :=
  let m : BitVec 64 := if D = 0#64 then 0#64 else BitVec.allOnes 64
  let q := (divVal N D).1
  let r := (divVal N D).2
  let lo := q * D
  [carryWord (~~~D) 0#64 true, N &&& m, q, r, lo, 0#64, carryWord lo r false,
   carryWord r (~~~D) true]

/-- `w` with words `k, …, k + 7` set to `divVals`. -/
def divExt (n d k : Nat) (w : Nat → BitVec 64) : Nat → BitVec 64 :=
  fun i => if i < k then w i else if i < k + 8 then (divVals (w n) (w d)).getD (i - k) 0#64 else w i

theorem divExt_lt {n d k i : Nat} {w : Nat → BitVec 64} (h : i < k) : divExt n d k w i = w i := by
  simp [divExt, h]

theorem divExt_at {n d k : Nat} {w : Nat → BitVec 64} (j : Nat) (hj : j < 8) :
    divExt n d k w (k + j) = (divVals (w n) (w d)).getD j 0#64 := by
  simp [divExt, show ¬ k + j < k by omega, show k + j < k + 8 by omega]

theorem qd_le (N D : BitVec 64) : (N / D).toNat * D.toNat ≤ N.toNat := by
  rw [BitVec.toNat_udiv]; exact Nat.div_mul_le_self _ _

theorem divW_comp (n d : Nat) :
    SlabComp V (divW n d) (fun k _ => n < k ∧ d < k) (fun k _ r => r.1 < k ∧ r.2 < k) := by
  refine SlabComp.block 8 (divRows n d) (fun k => [divMul d k]) (fun k => (k + 2, k + 3))
    (divW_run_eq n d) (divExt n d) (fun k w _ i hi => divExt_lt hi) ?_ ?_
    (fun k _ _ => ⟨by omega, by omega⟩)
  · intro k w h
    constructor
    · intro r hr i hi
      simp only [divRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [rowWords, linWords, carryRow, SlabLin.xor, SlabLin.not, SlabLin.word, SlabLin.shift,
          SlabLin.zero, SlabLin.const, sl1, sr63, topMask, topBitRow, gatedRow,
          SlabAndRow.eqLin] at hi <;> omega
    · intro r hr i hi
      simp only [List.mem_singleton] at hr
      subst hr
      simp [mulWords, divMul, linWords, SlabLin.word] at hi
      omega
  · intro k w h
    obtain ⟨hn, hd⟩ := h
    obtain ⟨N, hN⟩ : ∃ N, N = w n := ⟨_, rfl⟩
    obtain ⟨Dv, hD⟩ : ∃ Dv, Dv = w d := ⟨_, rfl⟩
    have wn : divExt n d k w n = N := by rw [hN]; exact divExt_lt hn
    have wd : divExt n d k w d = Dv := by rw [hD]; exact divExt_lt hd
    have w0 := divExt_at (n := n) (d := d) (k := k) (w := w) 0 (by omega)
    have w1 := divExt_at (n := n) (d := d) (k := k) (w := w) 1 (by omega)
    have w2 := divExt_at (n := n) (d := d) (k := k) (w := w) 2 (by omega)
    have w3 := divExt_at (n := n) (d := d) (k := k) (w := w) 3 (by omega)
    have w4 := divExt_at (n := n) (d := d) (k := k) (w := w) 4 (by omega)
    have w5 := divExt_at (n := n) (d := d) (k := k) (w := w) 5 (by omega)
    have w6 := divExt_at (n := n) (d := d) (k := k) (w := w) 6 (by omega)
    have w7 := divExt_at (n := n) (d := d) (k := k) (w := w) 7 (by omega)
    simp only [Nat.add_zero, divVals, List.getD_cons_zero, List.getD_cons_succ, ← hN, ← hD] at w0 w1 w2 w3 w4 w5 w6 w7
    generalize divExt n d k w = W at wn wd w0 w1 w2 w3 w4 w5 w6 w7
    rw [show (divVal N Dv).fst = N / Dv from rfl] at w2 w4 w6
    -- the zero test
    have r1 : (carryRow (SlabLin.word d).not SlabLin.zero (SlabLin.const 1#64) k).Sat W := by
      apply carryRow_holds _ _ _ _ _ (fun i hi => one_cin W i hi)
      rw [w0, eval_not, eval_word, wd, eval_zero, eval_const]; rfl
    have hz := zeroTest r1
    rw [wd] at hz
    have hm : ((topMask k).not).eval W = if Dv = 0#64 then 0#64 else BitVec.allOnes 64 := by
      rw [eval_not, topMask_eval, hz]
      by_cases h0 : Dv = 0#64 <;> simp [h0]
    have hzs : (topMask k).eval W = if Dv = 0#64 then BitVec.allOnes 64 else 0#64 := by
      rw [topMask_eval, hz]
      by_cases h0 : Dv = 0#64 <;> simp [h0]
    -- the product and the sum
    have hq : (N / Dv).toNat * Dv.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (qd_le N Dv) N.isLt
    have hlo : (N / Dv * Dv).toNat = (N / Dv).toNat * Dv.toNat := by
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hq]
    have hrv : ((divVal N Dv).2).toNat = if Dv = 0#64 then 0 else N.toNat % Dv.toNat := by
      unfold divVal; by_cases h0 : Dv = 0#64 <;> simp [h0, BitVec.toNat_umod]
    have hsum : (N / Dv * Dv).toNat + ((divVal N Dv).2).toNat =
        if Dv = 0#64 then 0 else N.toNat := by
      rw [hlo, hrv, BitVec.toNat_udiv]
      by_cases h0 : Dv = 0#64
      · simp [h0]
      · simp only [h0, ↓reduceIte]; exact Nat.div_add_mod' N.toNat Dv.toNat
    have hsum_lt : (N / Dv * Dv).toNat + ((divVal N Dv).2).toNat < 2 ^ 64 := by
      rw [hsum]; split <;> omega
    have r5 : (carryRow (SlabLin.word (k + 4)) (SlabLin.word (k + 3)) SlabLin.zero (k + 6)).Sat W := by
      apply carryRow_holds _ _ _ _ _ (fun i hi => zero_cin W i hi)
      rw [w6, eval_word, eval_word, w4, w3, eval_zero]; rfl
    have hs5 := carryRow_spec (fun i hi => zero_cin W i hi) r5
    simp only [eval_word, eval_zero, w4, w3, show ((0#64).getLsbD 0).toNat = 0 from rfl,
      Nat.add_zero, BitVec.xor_zero] at hs5
    have r8 : (carryRow (SlabLin.word (k + 3)) (SlabLin.word d).not (SlabLin.const 1#64)
        (k + 7)).Sat W := by
      apply carryRow_holds _ _ _ _ _ (fun i hi => one_cin W i hi)
      rw [w7, eval_word, eval_not, eval_word, w3, wd, eval_const]; rfl
    have hs8 := (carryRow_spec (fun i hi => one_cin W i hi) r8).1
    simp only [eval_word, eval_not, eval_const, w3, wd,
      show ((1#64).getLsbD 0).toNat = 1 from rfl] at hs8
    constructor
    · intro r hr
      simp only [divRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- `(b >>> 63) & m = 0`
        show (sr63 (k + 7)).eval W &&& ((topMask k).not).eval W ^^^ SlabLin.zero.eval W = 0#64
        rw [hm, eval_sr63, eval_zero, BitVec.xor_zero]
        by_cases h0 : Dv = 0#64
        · simp [h0]
        · simp only [h0, ↓reduceIte, BitVec.and_allOnes]
          have hlt : ((divVal N Dv).2).toNat < Dv.toNat := by
            rw [hrv, if_neg h0]
            exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h)))
          have := (lt_iff_no_carry hs8).2 hlt
          exact BitVec.eq_of_toNat_eq (by simpa using this)
      · exact r8
      · apply topBitRow_holds
        apply BitVec.eq_of_toNat_eq
        rw [hs5.1, if_neg (by omega)]; rfl
      · rw [eqLin_sat_iff, eval_xor, eval_xor, eval_word, eval_word, eval_sl1, eval_word, w4, w3, w1]
        apply BitVec.eq_of_toNat_eq
        rw [hs5.2, Nat.mod_eq_of_lt hsum_lt, hsum, BitVec.toNat_and]
        by_cases h0 : Dv = 0#64
        · simp [h0]
        · simp only [h0, ↓reduceIte, BitVec.toNat_allOnes]
          exact ((Nat.and_two_pow_sub_one_eq_mod N.toNat 64).trans (Nat.mod_eq_of_lt N.isLt)).symm
      · exact r5
      · rw [eqLin_sat_iff, eval_word, w5, eval_zero]
      · show (SlabLin.word (k + 2)).eval W &&& (topMask k).eval W ^^^ SlabLin.zero.eval W = 0#64
        rw [hzs, eval_word, w2, eval_zero, BitVec.xor_zero]
        by_cases h0 : Dv = 0#64
        · simp [h0, BitVec.udiv_zero]
        · simp [h0]
      · show (SlabLin.word n).eval W &&& ((topMask k).not).eval W ^^^ (SlabLin.word (k + 1)).eval W = 0#64
        rw [hm, eval_word, eval_word, wn, w1, BitVec.xor_self]
      · exact r1
    · intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      simp only [divMul, SlabMul64Row.Sat, eval_word]
      rw [w2, wd, w4, w5, hlo]
      simp

end Div

theorem divMod1_comp (x d : SlabLin) :
    SlabComp V (divMod1 x d) (fun n _ => LinLt n x ∧ LinLt n d)
      (fun n _ r => LinLt n r.1 ∧ LinLt n r.2) := by
  unfold divMod1
  refine SlabComp.bind' (((asWordW_comp x).frame (stable_linLt d)).pre fun _ _ h => h) fun i => ?_
  refine SlabComp.bind' (((asWordW_comp d).frame (fun n n' _ _ hn _ (h : i < n) =>
    (Nat.lt_of_lt_of_le h hn : i < n'))).pre fun _ _ h => ⟨h.2, h.1⟩) fun j => ?_
  refine SlabComp.bind' ((divW_comp i j).pre fun _ _ h => ⟨h.2, h.1⟩) fun r => ?_
  exact SlabComp.pure' _ fun _ _ h => ⟨LinLt.word h.1, LinLt.word h.2⟩

/-! ## 32-bit forms -/

theorem zextL_comp (t : SlabLin) :
    SlabComp V (zextL t) (fun n _ => LinLt n t) (fun n _ r => LinLt n r) :=
  (andL_comp t _).pre fun n _ h => ⟨h, LinLt.const n _⟩

theorem sextL_comp (t : SlabLin) :
    SlabComp V (sextL t) (fun n _ => LinLt n t) (fun n _ r => LinLt n r) := by
  unfold sextL
  split
  · rename_i l hl
    exact SlabComp.pure' _ fun _ _ h => h.of_terms (SlabLin.shift?_terms hl)
  exact SlabComp.bind' (shiftW_comp _ t) fun u => SlabComp.bind' (asWordW_comp u) fun i =>
    SlabComp.pure' _ fun _ _ h => LinLt.shift _ h

theorem ext32L_comp (signed : Bool) (t : SlabLin) :
    SlabComp V (ext32L signed t) (fun n _ => LinLt n t) (fun n _ r => LinLt n r) := by
  unfold ext32L
  split
  · exact sextL_comp t
  · exact zextL_comp t

theorem zextIf_comp (c : Bool) (y : SlabLin) :
    SlabComp V (zextIf c y) (fun n _ => LinLt n y) (fun n _ r => LinLt n r) := by
  unfold zextIf
  split
  · exact zextL_comp y
  · exact SlabComp.pure' _ fun _ _ h => h

/-! ## Shifts by a value -/

theorem stageW_comp (op : SlabShiftOp) (m x : SlabLin) :
    SlabComp V (stageW op m x) (fun n _ => LinLt n m ∧ LinLt n x) (fun n _ r => LinLt n r) := by
  unfold stageW
  refine SlabComp.bind' (((shiftW_comp op x).frame
    (Stable.and (stable_linLt m) (stable_linLt x))).pre fun _ _ h => ⟨h.2, h⟩) fun u => ?_
  refine SlabComp.bind' (((andL_comp m (x.xor u)).frame (stable_linLt x)).pre
    fun _ _ h => ⟨⟨h.2.1, h.2.2.xor h.1⟩, h.2.2⟩) fun _ => ?_
  exact SlabComp.pure' _ fun _ _ h => h.2.xor h.1

theorem stagesW_comp (sh : Nat → SlabShiftOp) (y : SlabLin) : ∀ (k : Nat) (x : SlabLin),
    SlabComp V (stagesW sh y k x) (fun n _ => LinLt n y ∧ LinLt n x) (fun n _ r => LinLt n r)
  | 0, _ => SlabComp.pure' _ fun _ _ h => h.2
  | k + 1, x => by
    unfold stagesW
    refine SlabComp.bind' (((stagesW_comp sh y k x).frame (stable_linLt y)).pre
      fun _ _ h => ⟨h, h.1⟩) fun x' => ?_
    refine SlabComp.bind' (((shiftW_comp (bcastOp k) y).frame
      (Stable.and (stable_linLt y) (stable_linLt x'))).pre fun _ _ h => ⟨h.2, h.2, h.1⟩) fun m => ?_
    exact (stageW_comp _ m x').pre fun _ _ h => ⟨h.1, h.2.2⟩

theorem amountW_comp (y : SlabLin) :
    SlabComp V (amountW y) (fun n _ => LinLt n y) (fun n _ r => LinLt n r) := by
  unfold amountW
  split
  · exact SlabComp.pure' _ fun _ _ h => h
  · exact bareW_comp y

theorem shiftAmtW_comp (sh : Nat → SlabShiftOp) (k : Nat) (bk : Option UInt64) (x y : SlabLin) :
    SlabComp V (shiftAmtW sh k bk x y) (fun n _ => LinLt n x ∧ LinLt n y) (fun n _ r => LinLt n r) := by
  cases bk with
  | some c => exact (shiftW_comp _ x).pre fun _ _ h => h.1
  | none =>
    exact SlabComp.bind' (((amountW_comp y).frame (stable_linLt x)).pre fun _ _ h => ⟨h.2, h.1⟩)
      fun a => stagesW_comp sh a k x

/-! ## ALU operations

Every operation is completed for all operand values: an operation the lowering does not lower
(`alu64Lowered`, `alu32Lowered` false) builds nothing. -/

/-- `m` then a second step whose precondition is `m`'s result and a form `x` that `m` does not
read, scoped. -/
theorem SlabComp.then2 {α β : Type} {m : SlabM α} {k : α → SlabM β} {x : SlabLin}
    {Pre : Nat → (Nat → BitVec 64) → Prop} {Mid : Nat → (Nat → BitVec 64) → α → Prop}
    {Post : Nat → (Nat → BitVec 64) → β → Prop}
    (hm : SlabComp V m Pre Mid)
    (hk : ∀ a, SlabComp V (k a) (fun n w => Mid n w a ∧ LinLt n x) Post) :
    SlabComp V (m >>= k) (fun n w => Pre n w ∧ LinLt n x) Post :=
  SlabComp.bind' (hm.frame (stable_linLt x)) hk

theorem alu64W_comp (ver : Version) (imm : Bool) (op : AluOp) (x y : SlabLin)
    (ak bk : Option UInt64) :
    SlabComp V (alu64W ver imm op x y ak bk) (fun n _ => LinLt n x ∧ LinLt n y)
      (fun n _ r => LinLt n r) := by
  cases op <;> simp only [alu64W]
  · exact add64_comp x y
  · split
    · exact (sub64_comp y x).pre fun _ _ h => ⟨h.2, h.1⟩
    · exact sub64_comp x y
  · exact mulOpW_comp 64 x y ak bk
  · refine ((SlabComp.then2 (zextIf_comp _ y) fun d => ?_).pre fun _ _ h => ⟨h.2, h.1⟩)
    exact SlabComp.bind' ((divMod1_comp x d).pre fun _ _ h => ⟨h.2, h.1⟩) fun _ =>
      SlabComp.pure' _ fun _ _ h => h.1
  · exact orL_comp x y
  · exact andL_comp x y
  · exact shiftAmtW_comp _ _ _ x y
  · exact shiftAmtW_comp _ _ _ x y
  · exact (sub64_comp SlabLin.zero x).pre fun n _ h => ⟨LinLt.zero n, h.1⟩
  · refine ((SlabComp.then2 (zextIf_comp _ y) fun d => ?_).pre fun _ _ h => ⟨h.2, h.1⟩)
    exact SlabComp.bind' ((divMod1_comp x d).pre fun _ _ h => ⟨h.2, h.1⟩) fun _ =>
      SlabComp.pure' _ fun _ _ h => h.2
  · exact SlabComp.pure' _ fun _ _ h => h.1.xor h.2
  · exact SlabComp.pure' _ fun _ _ h => h.2
  · exact shiftAmtW_comp _ _ _ x y
  · exact SlabComp.pure' _ fun n _ _ => LinLt.zero n
  · exact SlabComp.pure' _ fun n _ _ => LinLt.zero n
  · refine ((SlabComp.then2 (zextIf_comp _ y) fun d => ?_).pre fun _ _ h => ⟨h.2, h.1⟩)
    exact SlabComp.bind' ((mulL_comp x d).pre fun _ _ h => ⟨h.2, h.1⟩) fun _ =>
      SlabComp.pure' _ fun _ _ h => h.2
  · exact SlabComp.pure' _ fun n _ _ => LinLt.zero n
  · refine ((SlabComp.then2 (shiftW_comp _ y) fun u => ?_).pre fun _ _ h => ⟨h.2, h.1⟩)
    exact (orL_comp x u).pre fun _ _ h => ⟨h.2, h.1⟩

theorem alu32W_comp (ver : Version) (imm : Bool) (op : AluOp) (x y : SlabLin)
    (ak bk : Option UInt64) :
    SlabComp V (alu32W ver imm op x y ak bk) (fun n _ => LinLt n x ∧ LinLt n y)
      (fun n _ r => LinLt n r) := by
  cases op <;> simp only [alu32W]
  · exact SlabComp.bind' (add64_comp x y) fun t => ext32L_comp _ t
  · split
    · exact SlabComp.bind' ((sub64_comp y x).pre fun _ _ h => ⟨h.2, h.1⟩) fun t => ext32L_comp _ t
    · exact SlabComp.bind' (sub64_comp x y) fun t => ext32L_comp _ t
  · refine SlabComp.bind' (mulOpW_comp 32 x y ak bk) fun p => ?_
    split
    · exact zextL_comp p
    · exact ext32L_comp _ p
  · refine ((SlabComp.then2 (zextL_comp x) fun x' => ?_).pre fun _ _ h => h)
    refine SlabComp.bind' (((zextL_comp y).frame (stable_linLt x')).pre
      fun _ _ h => ⟨h.2, h.1⟩) fun y' => ?_
    exact SlabComp.bind' ((divMod1_comp x' y').pre fun _ _ h => ⟨h.2, h.1⟩) fun _ =>
      SlabComp.pure' _ fun _ _ h => h.1
  · exact SlabComp.bind' (orL_comp x y) fun t => zextL_comp t
  · split
    · exact (andL_comp x _).pre fun n _ h => ⟨h.1, LinLt.const n _⟩
    · exact SlabComp.bind' (andL_comp x y) fun t => zextL_comp t
  · exact SlabComp.bind' (shiftAmtW_comp _ _ _ x y) fun u => zextL_comp u
  · exact SlabComp.then2 (zextL_comp x) fun v => shiftAmtW_comp _ _ _ v y
  · exact ((SlabComp.bind' (sub64_comp SlabLin.zero x) fun t => zextL_comp t).pre
      fun n _ h => ⟨LinLt.zero n, h.1⟩)
  · refine ((SlabComp.then2 (zextL_comp x) fun x' => ?_).pre fun _ _ h => h)
    refine SlabComp.bind' (((zextL_comp y).frame (stable_linLt x')).pre
      fun _ _ h => ⟨h.2, h.1⟩) fun y' => ?_
    exact SlabComp.bind' ((divMod1_comp x' y').pre fun _ _ h => ⟨h.2, h.1⟩) fun _ =>
      SlabComp.pure' _ fun _ _ h => h.2
  · exact (zextL_comp _).pre fun _ _ h => h.1.xor h.2
  · split
    · exact (sextL_comp y).pre fun _ _ h => h.2
    · exact (zextL_comp y).pre fun _ _ h => h.2
  · exact SlabComp.then2 (sextL_comp x) fun t =>
      SlabComp.bind' (shiftAmtW_comp _ _ _ t y) fun u => zextL_comp u
  all_goals exact SlabComp.pure' _ fun n _ _ => LinLt.zero n

/-! ## Bytes -/

theorem partW_comp (k : Nat) (p : SlabLin × Bool) :
    SlabComp V (partW k p) (fun n _ => LinLt n p.1) (fun n _ r => LinLt n r) := by
  unfold partW
  split
  · exact SlabComp.pure' _ fun n _ _ => LinLt.const n _
  split
  · exact shiftW_comp _ _
  · exact SlabComp.bind' (shiftW_comp _ _) fun u => (andL_comp u _).pre fun n _ h =>
      ⟨h, LinLt.const n _⟩

theorem catW_comp : ∀ (k : Nat) (ps : List (SlabLin × Bool)),
    SlabComp V (catW k ps) (fun n _ => ∀ p ∈ ps, LinLt n p.1) (fun n _ r => LinLt n r)
  | _, [] => SlabComp.pure' _ fun n _ _ => LinLt.zero n
  | k, p :: ps => by
    unfold catW
    have hs : Stable (fun n (_ : Nat → BitVec 64) => ∀ q ∈ ps, LinLt n q.1) :=
      fun _ _ _ _ hn _ h q hq => (h q hq).mono hn
    refine SlabComp.bind' (((partW_comp k p).frame hs).pre fun _ _ h =>
      ⟨h p List.mem_cons_self, fun q hq => h q (List.mem_cons_of_mem _ hq)⟩) fun x => ?_
    refine SlabComp.bind' (((catW_comp (k + 1) ps).frame (stable_linLt x)).pre
      fun _ _ h => ⟨h.2, h.1⟩) fun r => ?_
    exact SlabComp.pure' _ fun _ _ h => h.2.xor h.1

theorem bselW_comp (i : Nat) (x : SlabLin) :
    SlabComp V (bselW i x) (fun n _ => LinLt n x) (fun n _ r => LinLt n r) := by
  unfold bselW
  exact SlabComp.bind' (shiftW_comp _ x) fun u => (andL_comp u _).pre fun n _ h =>
    ⟨h, LinLt.const n _⟩

theorem LinLt.xorShifts {n : Nat} {b : SlabLin} (h : LinLt n b) :
    ∀ (ops : List SlabShiftOp) (acc : SlabLin), LinLt n acc →
      LinLt n (ops.foldl (fun acc op => acc.xor (SolanaLift.Path.shiftBy op b)) acc)
  | [], _, ha => ha
  | op :: ops, _, ha => LinLt.xorShifts h ops _ (ha.xor (h.shiftBy op))

theorem swapW_comp (k : Nat) (x : SlabLin) :
    SlabComp V (swapW k x) (fun n _ => LinLt n x) (fun n _ r => LinLt n r) :=
  SlabComp.bind' (bareW_comp x) fun _ =>
    SlabComp.pure' _ fun n _ h => LinLt.xorShifts h _ _ (LinLt.zero n)

theorem endianW_comp (k : EndianKind) (x : SlabLin) :
    SlabComp V (endianW k x) (fun n _ => LinLt n x) (fun n _ r => LinLt n r) := by
  cases k
  · exact (andL_comp x _).pre fun n _ h => ⟨h, LinLt.const n _⟩
  · exact (andL_comp x _).pre fun n _ h => ⟨h, LinLt.const n _⟩
  · exact SlabComp.pure' _ fun _ _ h => h
  · exact swapW_comp _ x
  · exact swapW_comp _ x
  · exact swapW_comp _ x

theorem whenW_comp (c : Prop) [Decidable c] {m : SlabM SlabLin}
    {Pre : Nat → (Nat → BitVec 64) → Prop}
    (hm : c → SlabComp V m Pre (fun n _ r => LinLt n r)) :
    SlabComp V (whenW c m) Pre (fun n _ r => LinLt n r) := by
  unfold whenW
  split
  · exact hm (by assumption)
  · exact SlabComp.pure' _ fun n _ _ => LinLt.zero n

end SolanaLift.Path
