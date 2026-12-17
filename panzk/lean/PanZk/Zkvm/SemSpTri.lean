import PanZk.Zkvm.SemSpGrows
import PanZk.Zkvm.SemVmTranscriptSound

/-! # What the values of a region builder's operations satisfy

A status-`0` run of a region's operations satisfies every operation's equation
(`TransparentReplay.run_sat`: `OpsSat` against the final log and values). The
operations are built by an `SP` program, so the equations are best read off the
program: `Tri E P m Q` says that `m`, started with its value counter at `n`, adds
`simple` operations `X` (numbered from `n`), and that when their equations hold
of the valuation `E` and `P n` holds, `Q` holds of `m`'s result and the counter
after it. The valuation is fixed (the run's final values), so a fact proved
about a value stays true; the counter only grows (`tri_frame`), so a bound
`x < n` stays true.

The rules: one per primitive (`tri_emit`, and its instances `tri_const`,
`tri_xor`, `tri_or`, `tri_neZero`, `tri_add`, `tri_consRead`, `tri_trapIf`,
`tri_callC`), the composition rules `tri_pure`, `tri_bind`, `tri_ite`,
`tri_forIn`, consequence (`tri_conseq`) and framing (`tri_frame`, and
`tri_grows` for a program that only `Grows`, about whose values nothing is
needed). From them, the meaning of the reading and comparing builders of the
query phase: `readCells` and `arenaWordsAt` read the heap's words,
`neqWords` with a clear bit means the words agree, and `orAll` with a clear bit
means every disjunct's bit is clear. -/

namespace PanZk.Zkvm.SpTri

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.TransparentReplay (simple OpSat OpsSat outsSum outsSum_append opsSat_append cellWord maskOf_bit)
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.SpGrows (Grows)
open PanZk.Zkvm.SemVmTranscript (cellWord_ofNat)
open PanZk.Zkvm.SemVmQueryPhase (readCells neqWords orAll arenaWordsAt)

set_option autoImplicit false

/-- A valuation of a run: the heap, the sponge relation, the log and the values. -/
structure Env where
  heap : BitVec 64 → BitVec 64 × BitVec 64
  sponge : List (BitVec 64) → Prop
  log : List (Query × Reply)
  w : Nat → BitVec 64

/-- The equations of `ops`, the first at value id `n`, under `E`. -/
abbrev Env.Sat (E : Env) (n : Nat) (ops : List SOp) : Prop := OpsSat E.heap E.sponge E.log E.w n ops

/-- **`m` from a counter where `P` holds ends where `Q` holds of its result**: `m` adds the simple
operations `X` (last first) in front of those built, the counter advancing by their values, and if
their equations hold under `E` (numbered from the counter) and `P` holds of the counter, `Q` holds
of the result and the counter after `m`. -/
def Tri {α : Type} (E : Env) (P : Nat → Prop) (m : SP α) (Q : α → Nat → Prop) : Prop :=
  ∀ s : PB, ∃ X, (m.run s).2.ops = X ++ s.ops ∧ (m.run s).2.nvals = s.nvals + outsSum X.reverse ∧
    X.all simple = true ∧ (E.Sat s.nvals X.reverse → P s.nvals → Q (m.run s).1 (m.run s).2.nvals)

section Rules

variable (E : Env)

theorem tri_pure {α : Type} (Q : α → Nat → Prop) (a : α) : Tri E (Q a) (pure a) Q :=
  fun _ => ⟨[], rfl, rfl, rfl, fun _ h => h⟩

theorem tri_ret {α : Type} {P : Nat → Prop} {Q : α → Nat → Prop} (a : α) (h : ∀ n, P n → Q a n) :
    Tri E P (pure a) Q :=
  fun _ => ⟨[], rfl, rfl, rfl, fun _ hp => h _ hp⟩

theorem tri_bind {α β : Type} {P : Nat → Prop} {m : SP α} {R : α → Nat → Prop} {f : α → SP β}
    {Q : β → Nat → Prop} (hm : Tri E P m R) (hf : ∀ a, Tri E (R a) (f a) Q) : Tri E P (m >>= f) Q := by
  intro s
  obtain ⟨X, hX, nX, sX, qX⟩ := hm s
  obtain ⟨Y, hY, nY, sY, qY⟩ := hf (m.run s).1 (m.run s).2
  refine ⟨Y ++ X, ?_, ?_, ?_, fun hsat hP => ?_⟩
  · show ((f (m.run s).1).run (m.run s).2).2.ops = _
    rw [hY, hX, List.append_assoc]
  · show ((f (m.run s).1).run (m.run s).2).2.nvals = _
    rw [nY, nX, List.reverse_append, outsSum_append, Nat.add_assoc]
  · rw [List.all_append, sX, sY]; rfl
  · rw [List.reverse_append, Env.Sat, opsSat_append] at hsat
    have h1 := qX hsat.1 hP
    rw [← nX] at hsat
    exact qY hsat.2 h1

theorem tri_conseq {α : Type} {P P' : Nat → Prop} {m : SP α} {Q Q' : α → Nat → Prop} (h : Tri E P m Q)
    (hP : ∀ n, P' n → P n) (hQ : ∀ a n, Q a n → Q' a n) : Tri E P' m Q' := by
  intro s
  obtain ⟨X, hX, nX, sX, qX⟩ := h s
  exact ⟨X, hX, nX, sX, fun hsat hp => hQ _ _ (qX hsat (hP _ hp))⟩

/-- **Framing.** A fact that survives a larger counter survives `m`. -/
theorem tri_frame {α : Type} {P : Nat → Prop} {m : SP α} {Q : α → Nat → Prop} (h : Tri E P m Q)
    (R : Nat → Prop) (hR : ∀ n n', n ≤ n' → R n → R n') : Tri E (fun n => P n ∧ R n) m (fun a n => Q a n ∧ R n) := by
  intro s
  obtain ⟨X, hX, nX, sX, qX⟩ := h s
  exact ⟨X, hX, nX, sX, fun hsat hp => ⟨qX hsat hp.1, hR _ _ (by rw [nX]; omega) hp.2⟩⟩

/-- A program that only grows keeps every fact that survives a larger counter. -/
theorem tri_grows {α : Type} {m : SP α} (hm : Grows m) (R : Nat → Prop) (hR : ∀ n n', n ≤ n' → R n → R n') :
    Tri E R m (fun _ => R) := by
  intro s
  obtain ⟨X, hX, nX, sX⟩ := hm.ops s
  exact ⟨X, hX, nX, sX, fun _ hp => hR _ _ (by rw [nX]; omega) hp⟩

/-- **A fact assumed.** For a program that grows, a fact `F` on which its triple depends may be
taken as part of the precondition (the operations it adds do not depend on `F`). -/
theorem tri_assume {α : Type} {P : Nat → Prop} {m : SP α} {Q : α → Nat → Prop} (F : Prop) (hm : Grows m)
    (h : F → Tri E P m Q) : Tri E (fun n => F ∧ P n) m Q := by
  intro s
  obtain ⟨X, hX, nX, sX⟩ := hm.ops s
  refine ⟨X, hX, nX, sX, fun hsat ⟨hF, hp⟩ => ?_⟩
  obtain ⟨X', hX', -, -, qX⟩ := h hF s
  rw [hX] at hX'
  rw [List.append_cancel_right hX'] at hsat
  exact qX hsat hp

/-- A program that only grows, followed by `f`, under a fact that survives a larger counter. -/
theorem tri_seq {α β : Type} {m : SP α} {f : α → SP β} {R : Nat → Prop} {Q : β → Nat → Prop}
    (hm : Grows m) (hR : ∀ n n', n ≤ n' → R n → R n') (hf : ∀ a, Tri E R (f a) Q) : Tri E R (m >>= f) Q :=
  tri_bind E (tri_grows E hm R hR) hf

theorem tri_ite {α : Type} (c : Prop) [Decidable c] {P : Nat → Prop} {a b : SP α} {Q : α → Nat → Prop}
    (ha : c → Tri E P a Q) (hb : ¬c → Tri E P b Q) : Tri E P (if c then a else b) Q := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem tri_emit (op : SOp) (h : simple op = true) (P : Nat → Prop) :
    Tri E P (SP.emit op) (fun a n => P a ∧ n = a + op.outs ∧ OpSat E.heap E.sponge E.log E.w a op) :=
  fun s => ⟨[op], rfl, by show s.nvals + op.outs = s.nvals + (op.outs + 0); rfl, by simp [h],
    fun hsat hp => ⟨hp, rfl, hsat.1⟩⟩

/-- **A loop** over `l` whose body keeps the invariant `I i` (after `i` passes) and goes on. -/
theorem tri_forIn {α β : Type} (l : List α) (f : α → β → SP (ForInStep β)) (I : Nat → β → Nat → Prop)
    (hf : ∀ i (hi : i < l.length) b, Tri E (I i b) (f l[i] b) (fun r n => ∃ b', r = .yield b' ∧ I (i + 1) b' n))
    (init : β) : Tri E (I 0 init) (forIn l init f) (fun b n => I l.length b n) := by
  induction l generalizing I init with
  | nil => exact tri_pure E _ init
  | cons a as ih =>
    rw [List.forIn_cons]
    refine tri_bind E (hf 0 (by simp) init) fun r => ?_
    intro s
    cases r with
    | yield b' =>
      obtain ⟨X, hX, nX, sX, qX⟩ := ih (fun i => I (i + 1)) (fun i hi b => hf (i + 1) (by simp; omega) b) b' s
      exact ⟨X, hX, nX, sX, fun hsat ⟨b'', hb, hI⟩ => by
        cases hb
        exact qX hsat hI⟩
    | done b' => exact ⟨[], rfl, rfl, rfl, fun _ ⟨_, hb, _⟩ => by cases hb⟩

end Rules

/-! ## The primitives -/

section Prims

variable (E : Env) (P : Nat → Prop)

theorem tri_const (c : BitVec 64) : Tri E P (SP.const c) (fun a n => P a ∧ n = a + 1 ∧ E.w a = c) :=
  tri_emit E (.const c) rfl P

theorem tri_xor (x y : Nat) :
    Tri E P (SP.xor x y) (fun a n => P a ∧ n = a + 1 ∧ (x < a → y < a → E.w a = E.w x ^^^ E.w y)) :=
  tri_emit E (.xor x y) rfl P

theorem tri_or (x y : Nat) :
    Tri E P (SP.or x y) (fun a n => P a ∧ n = a + 1 ∧ (x < a → y < a → E.w a = E.w x ||| E.w y)) :=
  tri_emit E (.or x y) rfl P

theorem tri_add (x y : Nat) :
    Tri E P (SP.add x y) (fun a n => P a ∧ n = a + 1 ∧ (x < a → y < a → E.w a = E.w x + E.w y)) :=
  tri_emit E (.add x y) rfl P

theorem tri_neZero (x : Nat) :
    Tri E P (SP.neZero x) (fun a n => P a ∧ n = a + 1 ∧ (x < a → E.w a = maskOf (decide (E.w x ≠ 0#64)))) :=
  tri_emit E (.neZero x) rfl P

theorem tri_callC (c k a0 a1 : Nat) (cs : List Nat) :
    Tri E P (SP.callC c k a0 a1 cs) (fun a n => P a ∧ n = a + 1 ∧ OpSat E.heap E.sponge E.log E.w a (.call c k a0 a1 cs false)) :=
  tri_emit E (.call c k a0 a1 cs false) rfl P

theorem tri_consRead (c p : Nat) :
    Tri E P (SP.consRead c p) (fun r n => P r.1 ∧ r.2 = r.1 + 1 ∧ n = r.1 + 2 ∧
      (c < r.1 → p < r.1 → (E.w c).getLsbD 0 = true → E.w r.1 = (E.heap (E.w p)).1 ∧ E.w r.2 = (E.heap (E.w p)).2)) :=
  tri_bind E (tri_emit E (.consRead c p) rfl P) fun a =>
    tri_conseq E (tri_pure E (fun r n => P r.1 ∧ r.2 = r.1 + 1 ∧ n = r.1 + 2 ∧
      (c < r.1 → p < r.1 → (E.w c).getLsbD 0 = true → E.w r.1 = (E.heap (E.w p)).1 ∧ E.w r.2 = (E.heap (E.w p)).2))
      (a, a + 1)) (fun _ ⟨h1, h2, h3⟩ => ⟨h1, rfl, h2, h3⟩) fun _ _ h => h

theorem tri_trapIf (c : Nat) :
    Tri E P (SP.trapIf c) (fun _ n => ∃ a, P a ∧ n = a ∧ (c < a → (E.w c).getLsbD 0 = false)) :=
  tri_bind E (tri_emit E (.trap c) rfl P) fun a =>
    tri_conseq E (tri_pure E (fun _ n => ∃ a, P a ∧ n = a ∧ (c < a → (E.w c).getLsbD 0 = false)) ())
      (fun _ ⟨h1, h2, h3⟩ => ⟨a, h1, h2, h3⟩) fun _ _ h => h

theorem tri_addK (x : Nat) (k : BitVec 64) :
    Tri E P (SP.addK x k) (fun a n => (∃ b, P b ∧ a = b + 1) ∧ n = a + 1 ∧ (x < a → E.w a = E.w x + k)) :=
  tri_bind E (tri_const E P k) fun b =>
    tri_conseq E (tri_add E _ x b) (fun _ h => h) fun a n ⟨⟨hP, hb, hw⟩, h2, h3⟩ =>
      ⟨⟨b, hP, hb⟩, h2, fun hx => by rw [h3 hx (by omega), hw]⟩

end Prims

/-! ## Reading and comparing -/

section Read

variable (E : Env)

theorem getD_append_lt {α : Type} (l l' : List α) (d : α) (i : Nat) (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_ge {α : Type} (l l' : List α) (d : α) (i : Nat) (h : l.length ≤ i) :
    (l ++ l').getD i d = l'.getD (i - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- What `readCells en c _` has established after `i` cells, its words so far `ws`, at counter `n`. -/
def CellsInv (en c i : Nat) (ws : List Nat) (n : Nat) : Prop :=
  en < n ∧ c < n ∧ ws.length = 2 * i ∧ (∀ x ∈ ws, x < n) ∧ ∀ m < 2 * i, E.w (ws.getD m 0) = cellWord E.heap (E.w c) m

theorem cellsInv_step (en c i : Nat) (ws : List Nat) (hen : (E.w en).getLsbD 0 = true) (m : SP Nat)
    (hm : Tri E (CellsInv E en c i ws) m (fun ad n => CellsInv E en c i ws n ∧ ad < n ∧ E.w ad = E.w c + BitVec.ofNat 64 i)) :
    Tri E (CellsInv E en c i ws) (m >>= fun ad => SP.consRead en ad >>= fun x => pure (ForInStep.yield (ws ++ [x.1, x.2])))
      (fun r n => ∃ b', r = .yield b' ∧ CellsInv E en c (i + 1) b' n) := by
  refine tri_bind E hm fun ad => ?_
  refine tri_bind E (tri_consRead E _ en ad) fun xy => ?_
  obtain ⟨x, y⟩ := xy
  refine tri_conseq E (tri_pure E (fun r n => ∃ b', r = .yield b' ∧ CellsInv E en c (i + 1) b' n) _)
    (fun n ⟨⟨⟨h1, h2, h3, h4, h5⟩, hlt, hw⟩, hy, hn, hrd⟩ => ?_) fun _ _ h => h
  dsimp only at hy hn hrd
  subst hy hn
  obtain ⟨hx0, hx1⟩ := hrd h1 hlt hen
  refine ⟨_, rfl, by omega, by omega, by simp [h3]; omega, fun z hz => ?_, fun m hm => ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hz | rfl | rfl
    · have := h4 z hz; omega
    · omega
    · omega
  · by_cases hm' : m < 2 * i
    · rw [getD_append_lt _ _ _ _ (by omega)]
      exact h5 m hm'
    · rw [getD_append_ge _ _ _ _ (by omega), h3]
      unfold cellWord
      rcases (show m = 2 * i ∨ m = 2 * i + 1 by omega) with rfl | rfl
      · simp only [Nat.sub_self, List.getD_cons_zero, Nat.mul_mod_right, ite_true,
          show 2 * i / 2 = i by omega, hx0, hw]
      · simp only [show 2 * i + 1 - 2 * i = 1 by omega, List.getD_cons_succ, List.getD_cons_zero,
          show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega, hx1, hw]
        rfl

/-- **`readCells`.** Under an enabled reader, word `m` of the cells read is word `m` of the cells
from the address. -/
theorem tri_readCells (en c k : Nat) (hen : (E.w en).getLsbD 0 = true) :
    Tri E (fun n => en < n ∧ c < n) (readCells en c k) (fun ws n => CellsInv E en c k ws n) := by
  unfold readCells
  simp only [bind_pure]
  refine tri_conseq E (tri_forIn E (List.range k) _ (CellsInv E en c) ?_ [])
    (fun n h => ⟨h.1, h.2, rfl, by simp, fun m hm => absurd hm (by omega)⟩) fun ws n h => by
      rwa [List.length_range] at h
  intro i hi ws
  simp only [List.getElem_range]
  refine tri_ite E _ (fun h0 => cellsInv_step E en c i ws hen _ ?_) fun h0 => cellsInv_step E en c i ws hen _ ?_
  · subst h0
    exact tri_conseq E (tri_pure E _ c) (fun n h => ⟨h, h.2.1, (BitVec.add_zero _).symm⟩)
      fun _ _ h => h
  · refine tri_conseq E (tri_addK E _ c _) (fun _ h => h) fun a n ⟨⟨b, hP, hb⟩, hn, hw⟩ => ?_
    subst hb hn
    obtain ⟨h1, h2, h3, h4, h5⟩ := hP
    exact ⟨⟨by omega, by omega, h3, fun x hx => by have := h4 x hx; omega, h5⟩, by omega, hw (by omega)⟩

/-- **`arenaWordsAt`.** Under an enabled reader, word `j` read is word `w0 + j` of the heap's words
from cell `0`. -/
theorem tri_arenaWordsAt (en w0 k : Nat) (hen : (E.w en).getLsbD 0 = true) :
    Tri E (fun n => en < n) (arenaWordsAt en w0 k) (fun ws n => en < n ∧ ws.length = k ∧ (∀ x ∈ ws, x < n) ∧
      ∀ j < k, E.w (ws.getD j 0) = heapStream E.heap 0#64 (w0 + j)) := by
  unfold arenaWordsAt
  refine tri_bind E (tri_const E _ _) fun cb => ?_
  refine tri_bind E (tri_conseq E (tri_frame E (tri_readCells E en cb ((w0 % 2 + k + 1) / 2) hen)
    (fun _ => E.w cb = BitVec.ofNat 64 (w0 / 2)) fun _ _ _ h => h) (fun n ⟨h1, h2, h3⟩ => ⟨⟨by omega, by omega⟩, h3⟩)
    fun _ _ h => h) fun ws => ?_
  refine tri_ret E _ fun n ⟨⟨h1, _, h3, h4, h5⟩, hcb⟩ => ?_
  have hlen : ((ws.drop (w0 % 2)).take k).length = k := by
    simp only [List.length_take, List.length_drop, h3]; omega
  refine ⟨h1, hlen, fun x hx => h4 x (List.mem_of_mem_drop (List.mem_of_mem_take hx)), fun j hj => ?_⟩
  have hg : ((ws.drop (w0 % 2)).take k).getD j 0 = ws.getD (w0 % 2 + j) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ite_true, List.getElem?_drop]
  rw [hg, h5 _ (by omega), hcb, cellWord_ofNat]
  congr 1
  omega

theorem tri_xorMap : ∀ (ps : List (Nat × Nat)),
    Tri E (fun n => ∀ p ∈ ps, p.1 < n ∧ p.2 < n) (ps.mapM fun p => SP.xor p.1 p.2)
      (fun ds n => (∀ d ∈ ds, d < n) ∧ ((∀ d ∈ ds, E.w d = 0#64) → ∀ p ∈ ps, E.w p.1 = E.w p.2))
  | [] => tri_ret E [] fun _ _ => ⟨fun _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  | p :: ps => by
    rw [List.mapM_cons]
    refine tri_bind E (tri_xor E _ p.1 p.2) fun d => ?_
    refine tri_bind E (tri_conseq E (tri_frame E (tri_xorMap ps)
      (fun n => d < n ∧ E.w d = E.w p.1 ^^^ E.w p.2) fun _ _ h ⟨h1, h2⟩ => ⟨by omega, h2⟩)
      (fun n ⟨hb, hn, hw⟩ => ?_) fun _ _ h => h) fun ds => ?_
    · have h0 := hb p List.mem_cons_self
      subst hn
      exact ⟨fun q hq => by have := hb q (List.mem_cons_of_mem _ hq); omega, by omega, hw h0.1 h0.2⟩
    · refine tri_ret E _ fun n ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨fun x hx => ?_, fun hz q hq => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact h3
        · exact h1 x hx
      · rcases List.mem_cons.mp hq with rfl | hq
        · have := hz d List.mem_cons_self
          rw [h4] at this
          exact BitVec.xor_eq_zero_iff.mp this
        · exact h2 (fun x hx => hz x (List.mem_cons_of_mem _ hx)) q hq

/-- A fold of `or`s from `acc` gives a value id below the counter. -/
theorem tri_orFold_lt : ∀ (ds : List Nat) (acc : Nat),
    Tri E (fun n => acc < n) (ds.foldlM (fun a d => SP.or a d) acc) (fun r n => r < n)
  | [], acc => tri_pure E _ acc
  | d :: ds, acc => by
    rw [List.foldlM_cons]
    exact tri_bind E (tri_or E _ acc d) fun a =>
      tri_conseq E (tri_orFold_lt ds a) (fun n ⟨_, hn, _⟩ => by omega) fun _ _ h => h

/-- **A fold of `or`s.** A property of words that an `or` passes to both sides, held by the
result, is held by the start and every disjunct. -/
theorem tri_orFold (Z : BitVec 64 → Prop) (hZ : ∀ a b, Z (a ||| b) → Z a ∧ Z b) :
    ∀ (ds : List Nat) (acc : Nat),
      Tri E (fun n => acc < n ∧ ∀ d ∈ ds, d < n) (ds.foldlM (fun a d => SP.or a d) acc)
        (fun r n => r < n ∧ (Z (E.w r) → Z (E.w acc) ∧ ∀ d ∈ ds, Z (E.w d)))
  | [], acc => tri_ret E acc fun _ h => ⟨h.1, fun hz => ⟨hz, fun _ h => (nomatch h)⟩⟩
  | d :: ds, acc => by
    rw [List.foldlM_cons]
    refine tri_bind E (tri_or E _ acc d) fun a => ?_
    refine tri_conseq E (tri_frame E (tri_orFold Z hZ ds a) (fun n => acc < n ∧ d < n ∧ a < n ∧
      E.w a = E.w acc ||| E.w d) fun _ _ h ⟨h1, h2, h3, h4⟩ => ⟨by omega, by omega, by omega, h4⟩)
      (fun n ⟨⟨h1, h2⟩, hn, hw⟩ => ?_) fun r n ⟨⟨hr, hz⟩, _, _, _, hwa⟩ => ⟨hr, fun hzr => ?_⟩
    · have hd := h2 d List.mem_cons_self
      subst hn
      exact ⟨⟨by omega, fun x hx => by have := h2 x (List.mem_cons_of_mem _ hx); omega⟩, by omega, by omega,
        by omega, hw h1 hd⟩
    · obtain ⟨ha, hds⟩ := hz hzr
      rw [hwa] at ha
      obtain ⟨h1, h2⟩ := hZ _ _ ha
      exact ⟨h1, fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h2
        · exact hds x hx⟩

/-- `neqWords` gives a value id below the counter. -/
theorem tri_neqWords_lt (xs ys : List Nat) : Tri E (fun _ => True) (neqWords xs ys) (fun b n => b < n) := by
  unfold neqWords
  refine tri_seq E (SpGrows.grows_const _) (fun _ _ _ h => h) fun _ => ?_
  refine tri_seq E (SpGrows.grows_mapM _ (fun _ => SpGrows.grows_xor ..) _) (fun _ _ _ h => h) fun _ => ?_
  refine tri_seq E (SpGrows.grows_foldlM _ (fun _ _ => SpGrows.grows_or ..) _ _) (fun _ _ _ h => h) fun acc => ?_
  exact tri_conseq E (tri_neZero E _ acc) (fun _ h => h) fun b n ⟨_, hn, _⟩ => by omega

/-- **`neqWords`.** A clear result means each word of `xs` equals its partner in `ys`. -/
theorem tri_neqWords (xs ys : List Nat) :
    Tri E (fun n => ∀ x ∈ xs ++ ys, x < n) (neqWords xs ys)
      (fun b n => b < n ∧ ((E.w b).getLsbD 0 = false → ∀ p ∈ xs.zip ys, E.w p.1 = E.w p.2)) := by
  unfold neqWords
  have hf : (fun (p : Nat × Nat) => match p with | (x, y) => SP.xor x y) = fun p => SP.xor p.1 p.2 := by
    funext p; rfl
  rw [hf]
  refine tri_bind E (tri_const E _ 0#64) fun z => ?_
  refine tri_bind E (tri_conseq E (tri_frame E (tri_xorMap E (xs.zip ys)) (fun n => z < n ∧ E.w z = 0#64)
    fun _ _ h ⟨h1, h2⟩ => ⟨by omega, h2⟩) (fun n ⟨hb, hn, hw⟩ => ⟨fun p hp => ?_, by omega, hw⟩) fun _ _ h => h)
    fun ds => ?_
  · subst hn
    have := List.of_mem_zip hp
    exact ⟨by have := hb _ (List.mem_append_left _ this.1); omega,
      by have := hb _ (List.mem_append_right _ this.2); omega⟩
  refine tri_bind E (tri_conseq E (tri_frame E (tri_orFold E (· = 0#64) (fun a b h => BitVec.or_eq_zero_iff.mp h) ds z)
    (fun _ => (∀ d ∈ ds, E.w d = 0#64) → ∀ p ∈ xs.zip ys, E.w p.1 = E.w p.2) fun _ _ _ h => h)
    (fun n ⟨⟨h1, h2⟩, h3, _⟩ => ⟨⟨h3, h1⟩, h2⟩) fun _ _ h => h) fun acc => ?_
  refine tri_conseq E (tri_neZero E _ acc) (fun _ h => h) fun b n ⟨⟨⟨hacc, hz⟩, hds⟩, hn, hw⟩ => ⟨by omega, fun hb => ?_⟩
  rw [hw hacc, maskOf_bit, decide_eq_false_iff_not, Classical.not_not] at hb
  exact hds (hz hb).2

/-- **`orAll`.** A clear result means every disjunct of the suffix `B` is clear (only `B`'s value
ids need to be known below the counter). -/
theorem tri_orAll (A B : List Nat) :
    Tri E (fun n => ∀ x ∈ B, x < n) (orAll (A ++ B))
      (fun r n => r < n ∧ ((E.w r).getLsbD 0 = false → ∀ x ∈ B, (E.w x).getLsbD 0 = false)) := by
  unfold orAll
  refine tri_bind E (tri_const E _ 0#64) fun z => ?_
  rw [List.foldlM_append]
  refine tri_bind E (tri_conseq E (tri_frame E (tri_orFold_lt E A z) (fun n => ∀ x ∈ B, x < n)
    fun _ _ h hB x hx => by have := hB x hx; omega) (fun n ⟨hB, hn, _⟩ => ⟨by omega, fun x hx => by have := hB x hx; omega⟩) fun _ _ h => h)
    fun acc => ?_
  refine tri_conseq E (tri_orFold E (fun x => x.getLsbD 0 = false) (fun a b h => ?_) B acc) (fun _ h => h)
    fun r n ⟨hr, hz⟩ => ⟨hr, fun h => (hz h).2⟩
  rw [BitVec.getLsbD_or, Bool.or_eq_false_iff] at h
  exact h

end Read

#assert_std_axioms tri_pure tri_ret tri_bind tri_conseq tri_frame tri_grows tri_assume tri_seq tri_ite tri_emit
  tri_forIn tri_consRead tri_trapIf tri_addK tri_readCells tri_arenaWordsAt tri_xorMap tri_orFold_lt tri_orFold
  tri_neqWords_lt tri_neqWords tri_orAll

end PanZk.Zkvm.SpTri
