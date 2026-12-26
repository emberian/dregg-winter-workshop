-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.WRegionSlab
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.SlabSupercompile` — a cheaper circuit for the same statement, with a certificate

`Same a b`: circuits `a` and `b` have a witness on the same public words. A search outside Lean proposes a list of `Pass`es; `replay`
applies them to `a`, checking each, and `replay_same` says that whatever it returns is `Same` as `a`. The search is trusted for nothing.

* `Pass.subst facts`: each fact is a linear form that is zero on every satisfying witness (`Src.form`), solved for one word. Every reader of that
  word then reads the form (`SlabLinElim.elimWith`). The facts: a linear row, an AND with a constant mask, `x ∧ x`; two product rows, or two table
  reads, of the same operands; two words that two copies of one defining row determine.
  Rows that have become `0 = 0`, repeated rows, repeated products and repeated reads are then dropped (`tidy`), and the words that
  nothing reads any more (`Circuit.compact`).
* `Pass.shift m swap`: a product with zero or a power of two becomes two linear rows, of its low and its high half.
* `Pass.dead x kind r`, `Pass.deadMul lo hi m`: a row that defines a word nothing else reads.
* `Pass.fuse`: a carry row and the row of its sum become the one-row adder, when nothing else asks for the carries.
* `Pass.factor`: `c * a + c * b` becomes `c * (a + b)`, all modulo `2 ^ 64`: one product for two. The high halves must be unread, since the
  high half of the sum is not theirs.

Everything is over 64-bit words that wrap. Nothing here divides, so no rule needs a product not to overflow.

`costOf` counts what a circuit constrains; `Cost.weigh` is the one number that a bounty compares, under weights of its own.
-/

namespace Dsig.Compiler.SlabSupercompile

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl Dsig.Compiler.SlabCall Dsig.Compiler.SlabLinElim
open Dsig.Compiler.WRegion.Slab (bit carryWord_sat sumRow sumRow_sat bit_low bit_high)

set_option autoImplicit false

/-! ## The same statement -/

/-- The two circuits have a witness on the same public words. -/
def Same (a b : Circuit) : Prop := ∀ pub, (∃ w, a.Sat pub w) ↔ ∃ w, b.Sat pub w

theorem Same.refl (a : Circuit) : Same a a := fun _ => Iff.rfl
theorem Same.symm {a b : Circuit} (h : Same a b) : Same b a := fun p => (h p).symm
theorem Same.trans {a b c : Circuit} (h : Same a b) (k : Same b c) : Same a c := fun p => (h p).trans (k p)

/-! ## Moving a witness -/

/-- The words that a circuit's public words, table reads, tables and calls name: a pass over its rows leaves them alone. -/
def others (c : Circuit) : List Nat :=
  c.base.pubIoWords ++ c.base.shoutReads.flatMap readWordsOf ++ c.base.shoutTables.flatMap tableWords ++ callWords c

/-- `c` with other AND rows and products. -/
def withRows (c : Circuit) (A : List SlabAndRow) (M : List SlabMul64Row) : Circuit :=
  ⟨{ c.base with andRows := A, mulRows := M }, c.calls⟩

theorem sat_withRows {c : Circuit} (hb : c.base.blocks = []) {pub : List (BitVec 64)} {w w' : Nat → BitVec 64} (h : c.Sat pub w)
    (same : ∀ i ∈ others c, w' i = w i) {A : List SlabAndRow} {M : List SlabMul64Row} (hA : ∀ r ∈ A, r.Sat w') (hM : ∀ m ∈ M, m.Sat w') :
    (withRows c A M).Sat pub w' := by
  obtain ⟨⟨hlen, hpub, -, -, hreads⟩, hcalls⟩ := h
  refine ⟨⟨hlen, ?_, ?_, hM, ?_⟩, ?_⟩
  · intro k hk hkw
    exact (same _ (memL (memL (memL (List.getElem_mem (h := (hkw : k < c.base.pubIoWords.length))))))).trans (hpub k hk hkw)
  · intro r hr
    exact hA r (by simpa [withRows, SlabCircuit.allAndRows, hb] using hr)
  · intro rd hrd
    have hrd' : rd ∈ c.base.shoutReads := by simpa [withRows, SlabCircuit.allShoutReads, hb] using hrd
    refine read_sat_agree (fun i hi => same i ?_) (fun t ht i hi => same i ?_) (hreads rd (by simpa [SlabCircuit.allShoutReads, hb] using hrd'))
    · exact memL (memL (memR (List.mem_flatMap.2 ⟨rd, hrd', hi⟩)))
    · exact memL (memR (List.mem_flatMap.2 ⟨t, ht, hi⟩))
  · intro b hbm f hf r hr
    have port : ∀ i ∈ f.inWords r ++ f.outWords r, w' i = w i := fun i hi =>
      same i (memR (List.mem_flatMap.2 ⟨b, hbm, List.mem_flatMap.2 ⟨f, hf, List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, hi⟩⟩⟩))
    rw [List.map_congr_left fun i hi => port i (memL hi), List.map_congr_left fun i hi => port i (memR hi)]
    exact hcalls b hbm f hf r hr

/-- The way back: a witness of `c` from one of `c` with other rows. -/
theorem sat_back {c : Circuit} (hb : c.base.blocks = []) {A : List SlabAndRow} {M : List SlabMul64Row} {pub : List (BitVec 64)} {w w' : Nat → BitVec 64}
    (h : (withRows c A M).Sat pub w) (same : ∀ i ∈ others c, w' i = w i) (hA : ∀ r ∈ c.base.andRows, r.Sat w') (hM : ∀ m ∈ c.base.mulRows, m.Sat w') :
    c.Sat pub w' :=
  sat_withRows (c := withRows c A M) hb h same hA hM

theorem row_of {c : Circuit} {pub : List (BitVec 64)} {w : Nat → BitVec 64} (h : c.Sat pub w) {r : SlabAndRow} (hr : r ∈ c.base.andRows) : r.Sat w :=
  h.1.2.2.1 r (List.mem_append.2 (.inr hr))

theorem mul_of {c : Circuit} {pub : List (BitVec 64)} {w : Nat → BitVec 64} (h : c.Sat pub w) {m : SlabMul64Row} (hm : m ∈ c.base.mulRows) : m.Sat w :=
  h.1.2.2.2.1 m hm

/-! ## Forms with the same value -/

/-- The two forms differ by nothing once equal terms cancel. -/
def eqForm (x y : SlabLin) : Bool := (norm (x.xor y)).terms.isEmpty && (norm (x.xor y)).constWord == 0#64

theorem eqForm_eval {x y : SlabLin} (h : eqForm x y = true) (w : Nat → BitVec 64) : x.eval w = y.eval w := by
  simp only [eqForm, Bool.and_eq_true, beq_iff_eq] at h
  have e := eval_norm (x.xor y) w
  rw [eval_of_terms_nil h.1, h.2, eval_xor] at e
  exact BitVec.xor_eq_zero_iff.1 e.symm

def eqRow (r s : SlabAndRow) : Bool := eqForm r.a s.a && eqForm r.b s.b && eqForm r.c s.c

theorem eqRow_sat {r s : SlabAndRow} (h : eqRow r s = true) (w : Nat → BitVec 64) : r.Sat w ↔ s.Sat w := by
  simp only [eqRow, Bool.and_eq_true] at h
  unfold SlabAndRow.Sat
  rw [eqForm_eval h.1.1, eqForm_eval h.1.2, eqForm_eval h.2]

/-! ## Facts -/

/-- The form a row says is zero: a linear row, an AND with a constant mask that one operation of each term can carry, or `x ∧ x`. -/
def rowForm (r : SlabAndRow) : Option SlabLin :=
  match linPart r with
  | some L => some L
  | none =>
    if r.b.terms.isEmpty then (r.a.andConst? r.b.constWord).map (·.xor r.c)
    else if r.a.terms.isEmpty then (r.b.andConst? r.a.constWord).map (·.xor r.c)
    else if eqForm r.a r.b then some (r.a.xor r.c) else none

theorem rowForm_sat {r : SlabAndRow} {L : SlabLin} (h : rowForm r = some L) (w : Nat → BitVec 64) : r.Sat w ↔ L.eval w = 0#64 := by
  unfold rowForm at h
  split at h
  · rename_i L' hL
    cases h
    exact linPart_sat hL w
  · unfold SlabAndRow.Sat
    split at h
    · rename_i hb
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [eval_xor, SlabLin.andConst?_eval hl, eval_of_terms_nil hb]
    · split at h
      · rename_i ha
        obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
        rw [eval_xor, SlabLin.andConst?_eval hl, eval_of_terms_nil ha, BitVec.and_comm]
      · split at h
        · rename_i he
          cases h
          rw [eval_xor, ← eqForm_eval he, BitVec.and_self]
        · cases h

/-- The product row with its operands exchanged. -/
def swapMul (m : SlabMul64Row) : SlabMul64Row := ⟨m.rhs, m.lhs, m.lo, m.hi⟩

theorem swapMul_sat (m : SlabMul64Row) (w : Nat → BitVec 64) : (swapMul m).Sat w ↔ m.Sat w := by
  unfold SlabMul64Row.Sat swapMul
  rw [Nat.mul_comm]

/-- The two rows multiply the same two values. -/
def sameOperands (m n : SlabMul64Row) : Bool :=
  (eqForm m.lhs n.lhs && eqForm m.rhs n.rhs) || (eqForm m.lhs n.rhs && eqForm m.rhs n.lhs)

theorem halves {a b c d : BitVec 64} (h : a.toNat + 2 ^ 64 * b.toNat = c.toNat + 2 ^ 64 * d.toNat) : a = c ∧ b = d := by
  have := a.isLt; have := c.isLt
  exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩

theorem sameOperands_eval {m n : SlabMul64Row} (h : sameOperands m n = true) {w : Nat → BitVec 64} (hm : m.Sat w) (hn : n.Sat w) :
    m.lo.eval w = n.lo.eval w ∧ m.hi.eval w = n.hi.eval w := by
  unfold SlabMul64Row.Sat at hm hn
  simp only [sameOperands, Bool.or_eq_true, Bool.and_eq_true] at h
  apply halves
  rw [← hm, ← hn]
  rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [eqForm_eval e1, eqForm_eval e2]
  · rw [eqForm_eval e1, eqForm_eval e2, Nat.mul_comm]

/-- `2 ^ k * x` in two halves. -/
theorem pow_halves (x : BitVec 64) (k : Nat) (hk : k < 64) :
    2 ^ k * x.toNat = (x <<< k).toNat + 2 ^ 64 * (x >>> (64 - k)).toNat := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have split : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← Nat.pow_add]; congr 1; omega
  have : x.toNat / 2 ^ (64 - k) = x.toNat * 2 ^ k / 2 ^ 64 := by
    rw [split, Nat.mul_comm x.toNat, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos k)]
  rw [this, Nat.mul_comm (2 ^ k), Nat.mod_add_div]

/-- What the halves of a product are, as forms, when its left operand is zero or a power of two. -/
def powForms (m : SlabMul64Row) : Option (SlabLin × SlabLin) :=
  if m.lhs.terms.isEmpty then
    if m.lhs.constWord = 0#64 then some (SlabLin.zero, SlabLin.zero)
    else if m.lhs.constWord = 1#64 then some (m.rhs, SlabLin.zero)
    else
      match (List.range 64).find? fun k => m.lhs.constWord.toNat == 2 ^ k with
      | some k =>
        if 0 < k ∧ k < 64 then
          match m.rhs.shift? (.sll (UInt8.ofNat k)), m.rhs.shift? (.srl (UInt8.ofNat (64 - k))) with
          | some lo, some hi => some (lo, hi)
          | _, _ => none
        else none
      | none => none
  else none

theorem powForms_sat {m : SlabMul64Row} {lo hi : SlabLin} (h : powForms m = some (lo, hi)) (w : Nat → BitVec 64) :
    m.Sat w ↔ m.lo.eval w = lo.eval w ∧ m.hi.eval w = hi.eval w := by
  have key : (m.lhs.eval w).toNat * (m.rhs.eval w).toNat = (lo.eval w).toNat + 2 ^ 64 * (hi.eval w).toNat := by
    unfold powForms at h
    split at h
    · rename_i hc
      rw [eval_of_terms_nil hc]
      split at h
      · rename_i h0; cases h; rw [h0]; simp [eval_zero]
      · split at h
        · rename_i h1; cases h; rw [h1]; simp [eval_zero]
        · split at h
          · rename_i k hf
            have hp := List.find?_some hf
            simp only [beq_iff_eq] at hp
            split at h
            · rename_i hk
              split at h
              · rename_i l1 h1 e1 e2
                cases h
                have t1 : (UInt8.ofNat k).toNat = k := by simp [UInt8.toNat_ofNat']; omega
                have t2 : (UInt8.ofNat (64 - k)).toNat = 64 - k := by simp [UInt8.toNat_ofNat']; omega
                rw [SlabLin.shift?_eval e1, SlabLin.shift?_eval e2, eval_sll _ _ (by omega), eval_srl _ _ (by omega), t1, t2, hp]
                exact pow_halves _ k hk.2
              · cases h
            · cases h
          · cases h
    · cases h
  unfold SlabMul64Row.Sat
  rw [key]
  exact ⟨fun e => ⟨(halves e).1.symm, (halves e).2.symm⟩, fun e => by rw [e.1, e.2]⟩

/-- How a row determines a word: as its value (`rowDefines`), as the carries of a sum (`carryRow`), or as the sum itself (`sumDefines`). -/
inductive Kind where
  | row | carry | sum
  deriving DecidableEq, Repr, Inhabited

def Kind.step (k : Kind) (x : Nat) (r : SlabAndRow) : Step :=
  match k with
  | .row => .row x r
  | .carry => carryStep x r
  | .sum => .sum x r

theorem Kind.holds (k : Kind) (x : Nat) (r : SlabAndRow) (w : Nat → BitVec 64) : (k.step x r).Holds w ↔ r.Sat w := by cases k <;> exact Iff.rfl
theorem Kind.dsts (k : Kind) (x : Nat) (r : SlabAndRow) : (k.step x r).dsts = [x] := by cases k <;> rfl

/-- Row `r` determines word `x` from other words. -/
def Kind.defines (k : Kind) (x : Nat) (r : SlabAndRow) : Bool := (k.step x r).wf && !(k.step x r).reads.contains x

theorem insAll_mem : ∀ (l : List Nat) (m : Std.HashSet Nat) (a : Nat), a ∈ l ∨ m.contains a = true → (insAll m l).contains a = true
  | [], _, _, h => by rcases h with h | h; exact absurd h List.not_mem_nil; exact h
  | i :: l, m, a, h => by
    refine insAll_mem l (m.insert i) a ?_
    rw [Std.HashSet.contains_insert]
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr (by simp)
      · exact .inl h
    · exact .inr (by simp [h])

/-- Two witnesses of a defining row that agree on the words it reads agree on the word it defines. -/
theorem Kind.unique {k : Kind} {x : Nat} {r : SlabAndRow} (h : k.defines x r = true) {v w : Nat → BitVec 64} (hv : r.Sat v) (hw : r.Sat w)
    (agree : ∀ i ∈ (k.step x r).reads, v i = w i) : v x = w x := by
  simp only [Kind.defines, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  let known := insAll {} (k.step x r).reads
  have ok : stepsOk known [k.step x r] = true := by
    simp only [stepsOk, h.1, Bool.true_and, Bool.and_true, List.all_eq_true]
    exact fun i hi => insAll_mem _ _ i (.inl hi)
  have reach : (knownAfter known [k.step x r]).contains x = true := insAll_mem _ _ x (.inl (by rw [Kind.dsts]; exact List.mem_singleton_self x))
  have start : ∀ i, known.contains i = true → v i = w i := fun i hi => by
    rcases contains_insAll _ _ _ hi with h1 | h1
    · exact agree i h1
    · simp at h1
  have a := runSteps_eq w _ known v ok (fun s hs => by rw [List.mem_singleton.1 hs]; exact (k.holds x r w).2 hw) start x reach
  have b := runSteps_eq v _ known v ok (fun s hs => by rw [List.mem_singleton.1 hs]; exact (k.holds x r v).2 hv) (fun _ _ => rfl) x reach
  exact b.symm.trans a

/-- Why a linear form is zero on every satisfying witness. The numbers are places in the circuit's lists. -/
inductive Src where
  | row (j : Nat)
  | mulLo (j k : Nat) | mulHi (j k : Nat)
  | read (j k i : Nat)
  /-- Row `j` determines `x` as row `k` determines `y`. -/
  | copy (kind : Kind) (x y j k : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- `y` read as `x`. -/
def readAs (x y i : Nat) : Nat := if i = y then x else i

def Src.form (c : Circuit) : Src → Option SlabLin
  | .row j => (c.base.andRows[j]?).bind rowForm
  | .mulLo j k =>
    match c.base.mulRows[j]?, c.base.mulRows[k]? with
    | some m, some n => if sameOperands m n then some (m.lo.xor n.lo) else none
    | _, _ => none
  | .mulHi j k =>
    match c.base.mulRows[j]?, c.base.mulRows[k]? with
    | some m, some n => if sameOperands m n then some (m.hi.xor n.hi) else none
    | _, _ => none
  | .read j k i =>
    match c.base.shoutReads[j]?, c.base.shoutReads[k]? with
    | some a, some b =>
      match a.vals[i]?, b.vals[i]? with
      | some u, some v => if a.tableId = b.tableId ∧ eqForm a.addr b.addr = true then some (u.xor v) else none
      | _, _ => none
    | _, _ => none
  | .copy kind x y j k =>
    match c.base.andRows[j]?, c.base.andRows[k]? with
    | some r, some s =>
      if kind.defines x r && !(rowWords s).contains x && eqRow r (renRow (readAs x y) s) then some ((SlabLin.word x).xor (SlabLin.word y)) else none
    | _, _ => none

theorem Src.form_zero {c : Circuit} {s : Src} {L : SlabLin} (h : s.form c = some L) {pub : List (BitVec 64)}
    {w : Nat → BitVec 64} (hs : c.Sat pub w) : L.eval w = 0#64 := by
  cases s with
  | row j =>
    obtain ⟨r, hr, hf⟩ := Option.bind_eq_some_iff.1 h
    exact (rowForm_sat hf w).1 (row_of hs (List.mem_of_getElem? hr))
  | mulLo j k | mulHi j k =>
    simp only [Src.form] at h
    split at h
    · rename_i m n hm hn
      split at h
      · rename_i e
        cases h
        have := sameOperands_eval e (mul_of hs (List.mem_of_getElem? hm)) (mul_of hs (List.mem_of_getElem? hn))
        rw [eval_xor]
        first | rw [this.1, BitVec.xor_self] | rw [this.2, BitVec.xor_self]
      · cases h
    · cases h
  | read j k i =>
    simp only [Src.form] at h
    split at h
    · rename_i a b ha hb'
      split at h
      · rename_i u v hu hv
        split at h
        · rename_i e
          cases h
          have sat : ∀ rd ∈ c.base.shoutReads, rd.Sat c.base.shoutTables w := fun rd hrd => hs.1.2.2.2.2 rd (List.mem_append.2 (.inr hrd))
          obtain ⟨d, hd, _, _, va⟩ := sat a (List.mem_of_getElem? ha)
          obtain ⟨d', hd', _, _, vb⟩ := sat b (List.mem_of_getElem? hb')
          rw [e.1, hd'] at hd
          cases hd
          obtain ⟨iu, eu⟩ := List.getElem?_eq_some_iff.1 hu
          obtain ⟨iv, ev⟩ := List.getElem?_eq_some_iff.1 hv
          have p := va i iu
          have q := vb i iv
          rw [eu] at p
          rw [ev] at q
          rw [eval_xor, p, q, eqForm_eval e.2, BitVec.xor_self]
        · cases h
      · cases h
    · cases h
  | copy kind x y j k =>
    simp only [Src.form] at h
    split at h
    · rename_i r t hr ht
      split at h
      · rename_i e
        cases h
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at e
        obtain ⟨⟨hd, hx⟩, he⟩ := e
        have h1 := row_of hs (List.mem_of_getElem? hr)
        have h2 := row_of hs (List.mem_of_getElem? ht)
        have h3 : r.Sat (upd w x (w y)) := by
          rw [eqRow_sat he, renRow_sat]
          refine (row_sat_congr fun i hi => ?_).1 h2
          have ix : i ≠ x := fun e => hx (e ▸ hi)
          unfold readAs upd
          by_cases iy : i = y
          · simp [iy]
          · simp [iy, ix]
        have := Kind.unique hd h3 h1 fun i hi => by
          have ix : i ≠ x := by
            simp only [Kind.defines, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hd
            exact fun eq => hd.2 (eq ▸ hi)
          simp [upd, ix]
        rw [eval_xor, eval_word, eval_word, ← this]
        simp [upd]
      · cases h
    · cases h

/-! ## Substituting -/

/-- Solve the facts for their words in turn, each under those before it. -/
def solve (c : Circuit) : List (Nat × Src) → Subst × List Nat → Option (Subst × List Nat)
  | [], st => some st
  | (x, s) :: fs, (σ, order) =>
    match s.form c with
    | some L =>
      match solveFor x (norm (reduce σ L 8)) with
      | some e => solve c fs (σ.set! x (some e), x :: order)
      | none => none
    | none => none

theorem solve_holds {c : Circuit} {pub : List (BitVec 64)} {w : Nat → BitVec 64} (hs : c.Sat pub w) :
    ∀ (fs : List (Nat × Src)) (st st' : Subst × List Nat), HoldsAt st.1 w → solve c fs st = some st' → HoldsAt st'.1 w
  | [], _, _, h, e => by cases e; exact h
  | (x, s) :: fs, (σ, order), st', h, e => by
    simp only [solve] at e
    split at e
    · rename_i L hL
      split at e
      · rename_i f hf
        refine solve_holds hs fs _ st' (HoldsAt.set h (solveFor_eval hf ?_)) e
        rw [eval_norm, reduce_eval h]
        exact Src.form_zero hL hs
      · cases e
    · cases e

def substitution (c : Circuit) (fs : List (Nat × Src)) : Option Subst :=
  (solve c fs (Array.replicate c.base.numWords none, [])).map fun st => resolve st.1 st.2

theorem substitution_holds {c : Circuit} {fs : List (Nat × Src)} {σ : Subst} (h : substitution c fs = some σ) : Holds σ c := by
  intro pub w hs
  obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.1 h
  exact resolve_holds _ _ (solve_holds hs fs _ st (HoldsAt.empty _ w) hst)

/-- A row that holds of any words. -/
def idleRow (r : SlabAndRow) : Bool :=
  match rowForm r with
  | some L => eqForm L SlabLin.zero
  | none => false

theorem idleRow_sat {r : SlabAndRow} (h : idleRow r = true) (w : Nat → BitVec 64) : r.Sat w := by
  unfold idleRow at h
  split at h
  · rename_i L hL
    rw [rowForm_sat hL, eqForm_eval h, eval_zero]
  · cases h

/-- `l` with each element once, where it is first. -/
def once {α : Type} [DecidableEq α] (l : List α) : List α := l.eraseDups

/-- `c` with each table read once. -/
def readOnce (c : Circuit) : Circuit := ⟨{ c.base with shoutReads := once c.base.shoutReads }, c.calls⟩

theorem readOnce_same {c : Circuit} (hb : c.base.blocks = []) : Same c (readOnce c) := by
  have key : ∀ rd, rd ∈ (readOnce c).base.allShoutReads ↔ rd ∈ c.base.allShoutReads := fun rd => by
    simp [readOnce, SlabCircuit.allShoutReads, hb, once]
  intro pub
  refine exists_congr fun w => ?_
  exact and_congr (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h rd hrd => h rd ((key rd).1 hrd), fun h rd hrd => h rd ((key rd).2 hrd)⟩)))) Iff.rfl

/-- `c` without the rows and products that say nothing, or say it again. -/
def tidy (c : Circuit) : Circuit :=
  withRows c (once (c.base.andRows.filter fun r => !idleRow r)) (once c.base.mulRows)

theorem tidy_same {c : Circuit} (hb : c.base.blocks = []) : Same c (tidy c) := by
  intro pub
  constructor
  · rintro ⟨w, h⟩
    refine ⟨w, sat_withRows hb h (fun _ _ => rfl) (fun r hr => ?_) fun m hm => ?_⟩
    · exact row_of h (List.mem_filter.1 (List.mem_eraseDups.1 hr)).1
    · exact mul_of h (List.mem_eraseDups.1 hm)
  · rintro ⟨w, h⟩
    have back := sat_withRows (c := tidy c) (A := c.base.andRows) (M := c.base.mulRows) hb h (fun _ _ => rfl) (fun r hr => ?_) fun m hm => ?_
    · exact ⟨w, back⟩
    · by_cases i : idleRow r = true
      · exact idleRow_sat i w
      · exact row_of h (List.mem_eraseDups.2 (List.mem_filter.2 ⟨hr, by simp [i]⟩))
    · exact mul_of h (List.mem_eraseDups.2 hm)

/-! ## The passes -/

inductive Pass where
  | subst (facts : List (Nat × Src))
  | shift (m : SlabMul64Row) (swap : Bool)
  | dead (x : Nat) (kind : Kind) (r : SlabAndRow)
  | deadMul (lo hi : Nat) (m : SlabMul64Row)
  /-- `carries` and `sum` are the rows of `x = A + B + k`, with the carries in the word `c`; `one` is the row that says it alone. -/
  | fuse (c x : Nat) (A B : SlabLin) (k : Bool) (carries sum one : SlabAndRow)
  /-- `m` and `n` are `C * a` and `C * b`, `sum` is `x = lo m + lo n`; `one` is the row of `a + b`, in the word that `lo m` was. -/
  | factor (C a b : SlabLin) (l₁ h₁ l₂ h₂ x : Nat) (m n : SlabMul64Row) (sum one : SlabAndRow)
  deriving DecidableEq, Repr, Inhabited

/-- `l` with each operation written the one way `fit?` writes its selection of bits, where it does. -/
def plain (l : SlabLin) : SlabLin := ⟨l.constWord, l.terms.map fun t => (t.1, (SlabShiftOp.fit? t.2.src).getD t.2)⟩

theorem plain_eval (l : SlabLin) (w : Nat → BitVec 64) : (plain l).eval w = l.eval w := by
  have op : ∀ (o : SlabShiftOp) (x : BitVec 64), ((SlabShiftOp.fit? o.src).getD o).eval x = o.eval x := fun o x => by
    cases h : SlabShiftOp.fit? o.src with
    | none => rfl
    | some o' =>
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      show (o'.eval x).getLsbD i = _
      rw [SlabShiftOp.eval_of_src (SlabShiftOp.fit?_src h) x i hi, o.getLsbD_eval x i hi]
  unfold plain SlabLin.eval
  rw [List.foldl_map]
  simp only [op]

def plainRow (r : SlabAndRow) : SlabAndRow := ⟨plain r.a, plain r.b, plain r.c⟩

theorem plainRow_sat (r : SlabAndRow) (w : Nat → BitVec 64) : (plainRow r).Sat w ↔ r.Sat w := by
  unfold SlabAndRow.Sat plainRow
  rw [plain_eval, plain_eval, plain_eval]

/-- `r` says `z = x + y + k`. -/
def adds (r : SlabAndRow) (x y : SlabLin) (k : Bool) (z : Nat) : Bool :=
  match x.shift? (.sll 1), y.shift? (.sll 1) with
  | some x1, some y1 => eqRow (plainRow r) (plainRow (sumRow x y x1 y1 k z))
  | _, _ => false

theorem adds_sat {r : SlabAndRow} {x y : SlabLin} {k : Bool} {z : Nat} (h : adds r x y k z = true) (w : Nat → BitVec 64) :
    r.Sat w ↔ w z = x.eval w + y.eval w + bit k := by
  unfold adds at h
  split at h
  · rename_i x1 y1 hx hy
    rw [← plainRow_sat, eqRow_sat h, plainRow_sat]
    exact sumRow_sat (by rw [SlabLin.shift?_eval hx, eval_sll _ _ (by decide)]; rfl) (by rw [SlabLin.shift?_eval hy, eval_sll _ _ (by decide)]; rfl)
  · cases h

/-- `l` without `r`. -/
def without {α : Type} [DecidableEq α] (l : List α) (r : α) : List α := l.filter fun s => !decide (s = r)

theorem mem_without {α : Type} [DecidableEq α] {l : List α} {r s : α} : s ∈ without l r ↔ s ∈ l ∧ s ≠ r := by
  simp [without, List.mem_filter]

/-- None of `ws` is read by the rows `A`, the products `M`, or anything of `c` that is neither. -/
def unread (c : Circuit) (A : List SlabAndRow) (M : List SlabMul64Row) (ws : List Nat) : Bool :=
  (others c).all (fun i => !ws.contains i) && A.all (fun r => (rowWords r).all fun i => !ws.contains i) &&
    M.all fun m => (mulWords m).all fun i => !ws.contains i

theorem unread_spec {c : Circuit} {A : List SlabAndRow} {M : List SlabMul64Row} {ws : List Nat} (h : unread c A M ws = true)
    {v w : Nat → BitVec 64} (agree : ∀ i, i ∉ ws → v i = w i) :
    (∀ i ∈ others c, v i = w i) ∧ (∀ r ∈ A, r.Sat w → r.Sat v) ∧ ∀ m ∈ M, m.Sat w → m.Sat v := by
  simp only [unread, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  exact ⟨fun i hi => agree i (h.1.1 i hi), fun r hr => (row_sat_congr fun i hi => (agree i (h.1.2 r hr i hi)).symm).1,
    fun m hm => (mul_sat_congr fun i hi => (agree i (h.2 m hm i hi)).symm).1⟩

/-- No word of `ws` is a term of `l`. -/
def clear (l : SlabLin) (ws : List Nat) : Bool := (linWords l).all fun i => !ws.contains i

theorem clear_eval {l : SlabLin} {ws : List Nat} (h : clear l ws = true) {v w : Nat → BitVec 64} (agree : ∀ i, i ∉ ws → v i = w i) : l.eval v = l.eval w := by
  simp only [clear, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  exact eval_congr fun i hi => agree i (h i hi)

def mulIs (m : SlabMul64Row) (C a : SlabLin) (lo hi : Nat) : Bool :=
  ((eqForm m.lhs C && eqForm m.rhs a) || (eqForm m.lhs a && eqForm m.rhs C)) && eqForm m.lo (SlabLin.word lo) && eqForm m.hi (SlabLin.word hi)

theorem mulIs_sat {m : SlabMul64Row} {C a : SlabLin} {lo hi : Nat} (h : mulIs m C a lo hi = true) (w : Nat → BitVec 64) :
    m.Sat w ↔ (C.eval w).toNat * (a.eval w).toNat = (w lo).toNat + 2 ^ 64 * (w hi).toNat := by
  simp only [mulIs, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨h, e3⟩, e4⟩ := h
  unfold SlabMul64Row.Sat
  rw [eqForm_eval e3, eqForm_eval e4, eval_word, eval_word]
  rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [eqForm_eval e1, eqForm_eval e2]
  · rw [eqForm_eval e1, eqForm_eval e2, Nat.mul_comm]

def Pass.run (c : Circuit) : Pass → Option Circuit
  | .subst fs => (substitution c fs).bind fun σ => (elimWith σ [] c).bind fun d => (readOnce (tidy d)).compact
  | .shift m swap =>
    match powForms (if swap then swapMul m else m) with
    | some (lo, hi) =>
      if m ∈ c.base.mulRows then
        some (withRows c (.eqLin m.lo lo :: .eqLin m.hi hi :: c.base.andRows) (without c.base.mulRows m)) else none
    | none => none
  | .dead x kind r =>
    let A := without c.base.andRows r
    if r ∈ c.base.andRows ∧ kind.defines x r = true ∧ unread c A c.base.mulRows [x] = true then some (withRows c A c.base.mulRows) else none
  | .deadMul lo hi m =>
    let M := without c.base.mulRows m
    if m ∈ c.base.mulRows ∧ mulDefines lo hi m = true ∧ unread c c.base.andRows M [lo, hi] = true then some (withRows c c.base.andRows M) else none
  | .fuse q x A B k carries sum one =>
    let R := without (without c.base.andRows carries) sum
    match rowForm sum with
    | some L =>
      if carries ∈ c.base.andRows ∧ sum ∈ c.base.andRows ∧ eqRow carries (carryRow A B (SlabLin.const (bit k)) q) = true ∧
          eqForm L (((A.xor B).xor ((sl1 q).xor (SlabLin.const (bit k)))).xor (SlabLin.word x)) = true ∧ adds one A B k x = true ∧
          clear A [q] = true ∧ clear B [q] = true ∧ x ≠ q ∧ unread c R c.base.mulRows [q] = true
      then some (withRows c (one :: R) c.base.mulRows) else none
    | none => none
  | .factor C a b l₁ h₁ l₂ h₂ x m n sum one =>
    let R := without c.base.andRows sum
    let M := without (without c.base.mulRows m) n
    let ws := [l₁, h₁, l₂, h₂]
    if m ∈ c.base.mulRows ∧ n ∈ c.base.mulRows ∧ sum ∈ c.base.andRows ∧ mulIs m C a l₁ h₁ = true ∧ mulIs n C b l₂ h₂ = true ∧
        adds sum (SlabLin.word l₁) (SlabLin.word l₂) false x = true ∧ adds one a b false l₁ = true ∧ ws.Nodup ∧ x ∉ ws ∧
        clear C ws = true ∧ clear a ws = true ∧ clear b ws = true ∧ unread c R M ws = true
    then some (withRows c (one :: R) (⟨C, SlabLin.word l₁, SlabLin.word x, SlabLin.word h₁⟩ :: M)) else none

/-! ### Dead definitions -/

theorem upd_self (w : Nat → BitVec 64) (x : Nat) (v : BitVec 64) : upd w x v x = v := by simp [upd]
theorem upd_other (w : Nat → BitVec 64) (x : Nat) (v : BitVec 64) : ∀ i, i ∉ [x] → upd w x v i = w i := fun i hi => by
  simp only [List.mem_singleton] at hi; simp [upd, hi]

theorem sum_exists {x : Nat} {r : SlabAndRow} (h : sumDefines x r = true) (w : Nat → BitVec 64) : ∃ v, r.Sat (upd w x v) := by
  simp only [sumDefines, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨ha, hb⟩, hc⟩ := h
  have drop : ∀ (l : SlabLin) (v : BitVec 64), (dropWord x l).eval (upd w x v) = (dropWord x l).eval w := fun l v => eval_congr fun i hi => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hi
    have := (List.mem_filter.1 ht).2
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at this
    simp [upd, this]
  let v := sumWord ((dropWord x r.a).eval w) ((dropWord x r.b).eval w) ((dropWord x r.c).eval w)
  refine ⟨v, ?_⟩
  have s1 : SlabShiftOp.eval (.sll 1) v = v <<< 1 := eval_sll 1 _ (by decide)
  have ea := eval_dropWord x r.a (upd w x v)
  have eb := eval_dropWord x r.b (upd w x v)
  have ec := eval_dropWord x r.c (upd w x v)
  rw [ha, termsXor_cons, termsXor_nil, BitVec.xor_zero, upd_self, s1, drop] at ea
  rw [hb, termsXor_cons, termsXor_nil, BitVec.xor_zero, upd_self, s1, drop] at eb
  have ec : r.c.eval (upd w x v) = (dropWord x r.c).eval w ^^^ (v <<< 1 ^^^ v) := by
    rcases hc with hc | hc
    · rw [ec, hc, termsXor_cons, termsXor_cons, termsXor_nil, BitVec.xor_zero, upd_self, s1, drop]; rfl
    · rw [ec, hc, termsXor_cons, termsXor_cons, termsXor_nil, BitVec.xor_zero, upd_self, s1, drop, BitVec.xor_comm (SlabShiftOp.id.eval _)]; rfl
  unfold SlabAndRow.Sat
  rw [ea, eb, ec]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hv := sumWord_bit ((dropWord x r.a).eval w) ((dropWord x r.b).eval w) ((dropWord x r.c).eval w) i hi
  cases i with
  | zero =>
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, shl1_bit_zero, Bool.xor_false, Bool.false_xor]
    show ((_ && _) ^^ (_ ^^ v.getLsbD 0)) = false
    rw [show v.getLsbD 0 = _ from hv]
    simp only [sumBit]
    cases ((dropWord x r.a).eval w).getLsbD 0 <;> cases ((dropWord x r.b).eval w).getLsbD 0 <;> cases ((dropWord x r.c).eval w).getLsbD 0 <;> rfl
  | succ n =>
    have hp := sumWord_bit ((dropWord x r.a).eval w) ((dropWord x r.b).eval w) ((dropWord x r.c).eval w) n (by omega)
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, shl1_bit_succ _ _ hi]
    rw [show v.getLsbD (n + 1) = _ from hv, show v.getLsbD n = _ from hp]
    simp only [sumBit]
    cases ((dropWord x r.a).eval w).getLsbD (n + 1) <;> cases ((dropWord x r.b).eval w).getLsbD (n + 1) <;>
      cases ((dropWord x r.c).eval w).getLsbD (n + 1) <;> cases sumBit ((dropWord x r.a).eval w) ((dropWord x r.b).eval w) ((dropWord x r.c).eval w) n <;> rfl

theorem cin_bit {cin : SlabLin} (h : cinOk cin = true) (w : Nat → BitVec 64) : cin.eval w = bit ((cin.eval w).getLsbD 0) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  by_cases hi : i = 0
  · subst hi; rw [bit_low]
  · rw [cinOk_bits h w i (by omega), bit_high _ i (by omega)]

/-- Whatever the other words are, the word that a row defines can be chosen to satisfy it. -/
theorem Kind.exists_ {k : Kind} {x : Nat} {r : SlabAndRow} (h : k.defines x r = true) (w : Nat → BitVec 64) : ∃ v, r.Sat (upd w x v) := by
  simp only [Kind.defines, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨hw, hr⟩ := h
  cases k with
  | row =>
    refine ⟨rowVal x r w, (rowDefines_sat hw _).2 ?_⟩
    rw [upd_self]
    exact rowVal_congr hw fun i hi => (upd_other w x _ i (by rw [List.mem_singleton]; exact fun e => hr (e ▸ hi))).symm
  | carry =>
    have ok : rowCarries x _ _ _ r = true := hw
    simp only [rowCarries, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨er, ec⟩ := ok
    simp only [Kind.step, carryStep, Step.reads, List.mem_append, not_or] at hr
    rw [← er]
    generalize (⟨r.a.constWord ^^^ r.c.constWord, r.a.terms.take (r.a.terms.length - 1 - (r.c.terms.drop 2).length)⟩ : SlabLin) = A at hr ⊢
    generalize (⟨r.b.constWord ^^^ r.c.constWord, r.b.terms.take (r.b.terms.length - 1 - (r.c.terms.drop 2).length)⟩ : SlabLin) = B at hr ⊢
    generalize (⟨r.c.constWord, r.c.terms.drop 2⟩ : SlabLin) = K at hr ec ⊢
    obtain ⟨k0, hk⟩ : ∃ k0, K.eval w = bit k0 := ⟨_, cin_bit ec w⟩
    refine ⟨carryWord (A.eval w) (B.eval w) k0, ?_⟩
    have same : ∀ l : SlabLin, x ∉ linWords l → l.eval (upd w x (carryWord (A.eval w) (B.eval w) k0)) = l.eval w := fun l hl =>
      eval_congr fun i hi => upd_other w x _ i (by rw [List.mem_singleton]; exact fun e => hl (e ▸ hi))
    have eA := same A hr.1.1
    have eB := same B hr.1.2
    have eK := same K hr.2
    simp only [carryRow, SlabAndRow.Sat, eval_xor, eval_word, eval_sl1, upd_self]
    rw [eA, eB, eK, hk]
    exact carryWord_sat _ _ _
  | sum => exact sum_exists hw w

theorem mul_halves (a b : BitVec 64) :
    a.toNat * b.toNat = (BitVec.ofNat 64 (a.toNat * b.toNat)).toNat + 2 ^ 64 * (BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)).toNat := by
  have : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' a.isLt b.isLt
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem linWords_word (i : Nat) : linWords (SlabLin.word i) = [i] := rfl

/-- **Every pass keeps the statement.** -/
theorem Pass.run_same {c d : Circuit} (hb : c.base.blocks = []) {p : Pass} (h : p.run c = some d) : Same c d ∧ d.base.blocks = [] := by
  cases p with
  | subst fs =>
    simp only [Pass.run, Option.bind_eq_some_iff] at h
    obtain ⟨σ, hσ, e, he, hd⟩ := h
    have eb : e.base.blocks = [] := by
      unfold elimWith at he
      split at he
      · cases he; exact hb
      · cases he
    have first : Same c e := fun pub => ⟨fun ⟨w, hw⟩ => ⟨w, elimWith_complete he (substitution_holds hσ) pub w hw⟩,
      fun ⟨w, hw⟩ => ⟨_, (elimWith_sound he pub w hw).1⟩⟩
    refine ⟨((first.trans (tidy_same eb)).trans (readOnce_same (c := tidy e) eb)).trans fun pub => ⟨fun ⟨w, hw⟩ => ⟨_, compact_complete _ _ hd pub w hw⟩, fun ⟨w, hw⟩ => ?_⟩, ?_⟩
    · exact compact_carries _ _ hd pub _ (fun v hv => ⟨v, hv⟩) w hw
    · unfold Circuit.compact at hd
      dsimp only at hd
      split at hd
      · cases hd; rfl
      · cases hd
  | shift m swap =>
    simp only [Pass.run] at h
    split at h
    · rename_i lo hi hp
      split at h
      · rename_i hm
        cases h
        have halves_ : ∀ w : Nat → BitVec 64, m.Sat w ↔ m.lo.eval w = lo.eval w ∧ m.hi.eval w = hi.eval w := fun w => by
          cases swap with
          | false => exact powForms_sat (m := m) hp w
          | true => exact (swapMul_sat m w).symm.trans (powForms_sat (m := swapMul m) hp w)
        refine ⟨fun pub => exists_congr fun w => ⟨fun hw => ?_, fun hw => ?_⟩, hb⟩
        · have e := (halves_ w).1 (mul_of hw hm)
          refine sat_withRows hb hw (fun _ _ => rfl) (fun r hr => ?_) fun n hn => mul_of hw (mem_without.1 hn).1
          rcases List.mem_cons.1 hr with rfl | hr
          · exact (eqLin_sat_iff w _ _).2 e.1
          · rcases List.mem_cons.1 hr with rfl | hr
            · exact (eqLin_sat_iff w _ _).2 e.2
            · exact row_of hw hr
        · refine sat_back hb hw (fun _ _ => rfl) (fun r hr => row_of hw (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))) fun n hn => ?_
          by_cases e : n = m
          · rw [e]
            exact (halves_ w).2 ⟨(eqLin_sat_iff w _ _).1 (row_of hw (List.mem_cons_self ..)),
              (eqLin_sat_iff w _ _).1 (row_of hw (List.mem_cons_of_mem _ (List.mem_cons_self ..)))⟩
          · exact mul_of hw (mem_without.2 ⟨hn, e⟩)
      · cases h
    · cases h
  | dead x kind r =>
    simp only [Pass.run] at h
    split at h
    · rename_i ok
      obtain ⟨_, hd, hu⟩ := ok
      cases h
      refine ⟨fun pub => ⟨fun ⟨w, hw⟩ => ⟨w, sat_withRows hb hw (fun _ _ => rfl) (fun s hs => row_of hw (mem_without.1 hs).1) fun m hm => mul_of hw hm⟩,
        fun ⟨w, hw⟩ => ?_⟩, hb⟩
      obtain ⟨v, hv⟩ := Kind.exists_ hd w
      obtain ⟨u1, u2, u3⟩ := unread_spec hu (upd_other w x v)
      refine ⟨upd w x v, sat_back hb hw u1 (fun s hs => ?_) fun m hm => u3 m hm (mul_of hw hm)⟩
      by_cases e : s = r
      · exact e ▸ hv
      · exact u2 s (mem_without.2 ⟨hs, e⟩) (row_of hw (mem_without.2 ⟨hs, e⟩))
    · cases h
  | deadMul lo hi m =>
    simp only [Pass.run] at h
    split at h
    · rename_i ok
      obtain ⟨_, hd, hu⟩ := ok
      cases h
      refine ⟨fun pub => ⟨fun ⟨w, hw⟩ => ⟨w, sat_withRows hb hw (fun _ _ => rfl) (fun s hs => row_of hw hs) fun n hn => mul_of hw (mem_without.1 hn).1⟩,
        fun ⟨w, hw⟩ => ?_⟩, hb⟩
      simp only [mulDefines, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hd
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlo, hhi⟩, hne⟩, -⟩, -⟩, a1⟩, a2⟩, b1⟩, b2⟩ := hd
      let v := upd (upd w lo (mulLo m w)) hi (mulHi m w)
      have agree : ∀ i, i ∉ [lo, hi] → v i = w i := fun i hi' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi'
        simp [v, upd, hi'.1, hi'.2]
      obtain ⟨u1, u2, u3⟩ := unread_spec hu agree
      refine ⟨v, sat_back hb hw u1 (fun s hs => u2 s hs (row_of hw hs)) fun n hn => ?_⟩
      by_cases e : n = m
      · subst e
        have la : n.lhs.eval v = n.lhs.eval w := eval_congr fun i hi' => agree i (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨fun e => a1 (e ▸ hi'), fun e => a2 (e ▸ hi')⟩)
        have lb : n.rhs.eval v = n.rhs.eval w := eval_congr fun i hi' => agree i (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨fun e => b1 (e ▸ hi'), fun e => b2 (e ▸ hi')⟩)
        have v1 : v lo = mulLo n w := by simp [v, upd, hne]
        have v2 : v hi = mulHi n w := by simp [v, upd]
        unfold SlabMul64Row.Sat
        rw [bareWord?_eq hlo, bareWord?_eq hhi, eval_word, eval_word, la, lb, v1, v2]
        exact mul_halves _ _
      · exact u3 n (mem_without.2 ⟨hn, e⟩) (mul_of hw (mem_without.2 ⟨hn, e⟩))
    · cases h
  | fuse q x A B k carries sum one =>
    simp only [Pass.run] at h
    split at h
    · rename_i L hL
      split at h
      · rename_i ok
        obtain ⟨m1, m2, hc, hf, ho, cA, cB, xq, hu⟩ := ok
        cases h
        have kbits : ∀ (w : Nat → BitVec 64) i, 0 < i → ((SlabLin.const (bit k)).eval w).getLsbD i = false := fun w i hi => by
          rw [eval_const]; exact bit_high k i hi
        have total : ∀ w : Nat → BitVec 64, carries.Sat w → (L.eval w = 0#64 ↔ w x = A.eval w + B.eval w + bit k) := by
          intro w hw
          have s := (carryRow_spec (kbits w) ((eqRow_sat hc w).1 hw)).2
          have e : A.eval w ^^^ B.eval w ^^^ ((w q <<< 1) ^^^ bit k) = A.eval w + B.eval w + bit k := by
            apply BitVec.eq_of_toNat_eq
            rw [eval_const] at s
            rw [s, bit_low]
            cases k <;> simp [bit, BitVec.toNat_add]
          rw [eqForm_eval hf, eval_xor, eval_xor, eval_xor, eval_xor, eval_sl1, eval_const, eval_word, e, BitVec.xor_eq_zero_iff]
          exact eq_comm
        refine ⟨fun pub => ⟨fun ⟨w, hw⟩ => ⟨w, sat_withRows hb hw (fun _ _ => rfl) (fun s hs => ?_) fun m hm => mul_of hw hm⟩, fun ⟨w, hw⟩ => ?_⟩, hb⟩
        · rcases List.mem_cons.1 hs with rfl | hs
          · exact (adds_sat ho w).2 ((total w (row_of hw m1)).1 ((rowForm_sat hL w).1 (row_of hw m2)))
          · exact row_of hw (mem_without.1 (mem_without.1 hs).1).1
        · let v := upd w q (carryWord (A.eval w) (B.eval w) k)
          have agree := upd_other w q (carryWord (A.eval w) (B.eval w) k)
          obtain ⟨u1, u2, u3⟩ := unread_spec hu agree
          have vA : A.eval v = A.eval w := clear_eval cA agree
          have vB : B.eval v = B.eval w := clear_eval cB agree
          have sc : carries.Sat v := by
            rw [eqRow_sat hc]
            simp only [carryRow, SlabAndRow.Sat, eval_xor, eval_word, eval_sl1, eval_const]
            rw [vA, vB, show v q = _ from upd_self w q _]
            exact carryWord_sat _ _ _
          have ss : sum.Sat v := by
            rw [rowForm_sat hL, total v sc, vA, vB, show v x = w x from agree x (by simpa using xq)]
            exact (adds_sat ho w).1 (row_of hw (List.mem_cons_self ..))
          refine ⟨v, sat_back hb hw u1 (fun s hs => ?_) fun m hm => u3 m hm (mul_of hw hm)⟩
          by_cases e1 : s = carries
          · exact e1 ▸ sc
          · by_cases e2 : s = sum
            · exact e2 ▸ ss
            · have : s ∈ without (without c.base.andRows carries) sum := mem_without.2 ⟨mem_without.2 ⟨hs, e1⟩, e2⟩
              exact u2 s this (row_of hw (List.mem_cons_of_mem _ this))
      · cases h
    · cases h
  | factor C a b l₁ h₁ l₂ h₂ x m n sum one =>
    simp only [Pass.run] at h
    split at h
    · rename_i ok
      obtain ⟨m1, m2, m3, hm, hn, hs, ho, nd, hx, cC, ca, cb, hu⟩ := ok
      cases h
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at nd hx
      obtain ⟨⟨d1, d2, d3⟩, ⟨d4, d5⟩, d6⟩ := nd
      obtain ⟨x1, x2, x3, x4⟩ := hx
      have b0 : ∀ v : BitVec 64, v + bit false = v := fun v => by simp [bit]
      refine ⟨fun pub => ⟨fun ⟨w, hw⟩ => ?_, fun ⟨w, hw⟩ => ?_⟩, hb⟩
      · -- the sum of the operands, and the high half of its product
        let s := a.eval w + b.eval w
        let v := upd (upd w l₁ s) h₁ (BitVec.ofNat 64 ((C.eval w).toNat * s.toNat / 2 ^ 64))
        have agree : ∀ i, i ∉ [l₁, h₁, l₂, h₂] → v i = w i := fun i hi => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
          simp [v, upd, hi.1, hi.2.1]
        obtain ⟨u1, u2, u3⟩ := unread_spec hu agree
        have p := (mulIs_sat hm w).1 (mul_of hw m1)
        have q := (mulIs_sat hn w).1 (mul_of hw m2)
        have r := (adds_sat hs w).1 (row_of hw m3)
        rw [eval_word, eval_word, b0] at r
        have v1 : v l₁ = s := by simp [v, upd, d1]
        have v2 : v h₁ = BitVec.ofNat 64 ((C.eval w).toNat * s.toNat / 2 ^ 64) := by simp [v, upd]
        have v3 : v x = BitVec.ofNat 64 ((C.eval w).toNat * s.toNat) := by
          rw [agree x (by simp [x1, x2, x3, x4]), r]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, show s.toNat = ((a.eval w).toNat + (b.eval w).toNat) % 2 ^ 64 from BitVec.toNat_add ..,
            Nat.mul_mod_mod, Nat.mul_add, p, q]
          omega
        refine ⟨v, sat_withRows hb hw u1 (fun t ht => ?_) fun t ht => ?_⟩
        · rcases List.mem_cons.1 ht with rfl | ht
          · rw [adds_sat ho, clear_eval ca agree, clear_eval cb agree, b0, v1]
          · exact u2 t ht (row_of hw (mem_without.1 ht).1)
        · rcases List.mem_cons.1 ht with rfl | ht
          · unfold SlabMul64Row.Sat
            dsimp only
            rw [clear_eval cC agree, eval_word, eval_word, eval_word, v1, v2, v3]
            exact mul_halves _ _
          · exact u3 t ht (mul_of hw (mem_without.1 (mem_without.1 ht).1).1)
      · -- the two products again
        let P := (C.eval w).toNat * (a.eval w).toNat
        let Q := (C.eval w).toNat * (b.eval w).toNat
        let v := upd (upd (upd (upd w l₁ (BitVec.ofNat 64 P)) h₁ (BitVec.ofNat 64 (P / 2 ^ 64))) l₂ (BitVec.ofNat 64 Q)) h₂ (BitVec.ofNat 64 (Q / 2 ^ 64))
        have agree : ∀ i, i ∉ [l₁, h₁, l₂, h₂] → v i = w i := fun i hi => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
          simp [v, upd, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
        obtain ⟨u1, u2, u3⟩ := unread_spec hu agree
        have v1 : v l₁ = BitVec.ofNat 64 P := by simp [v, upd, d1, d2, d3]
        have v2 : v h₁ = BitVec.ofNat 64 (P / 2 ^ 64) := by simp [v, upd, d4, d5]
        have v3 : v l₂ = BitVec.ofNat 64 Q := by simp [v, upd, d6]
        have v4 : v h₂ = BitVec.ofNat 64 (Q / 2 ^ 64) := by simp [v, upd]
        have s := (adds_sat ho w).1 (row_of hw (List.mem_cons_self ..))
        rw [b0] at s
        have t := mul_of hw (List.mem_cons_self ..)
        unfold SlabMul64Row.Sat at t
        dsimp only at t
        rw [eval_word, eval_word, eval_word, s] at t
        have total : v x = v l₁ + v l₂ := by
          rw [agree x (by simp [x1, x2, x3, x4]), v1, v3]
          apply BitVec.eq_of_toNat_eq
          have low : (w x).toNat = (C.eval w).toNat * (a.eval w + b.eval w).toNat % 2 ^ 64 := by have := (w x).isLt; omega
          rw [low, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mul_add, ← Nat.add_mod]
        refine ⟨v, sat_back hb hw u1 (fun r hr => ?_) fun r hr => ?_⟩
        · by_cases e : r = sum
          · rw [e, adds_sat hs, eval_word, eval_word, b0]; exact total
          · exact u2 r (mem_without.2 ⟨hr, e⟩) (row_of hw (List.mem_cons_of_mem _ (mem_without.2 ⟨hr, e⟩)))
        · by_cases e1 : r = m
          · rw [e1, mulIs_sat hm, clear_eval cC agree, clear_eval ca agree, v1, v2]; exact mul_halves _ _
          · by_cases e2 : r = n
            · rw [e2, mulIs_sat hn, clear_eval cC agree, clear_eval cb agree, v3, v4]; exact mul_halves _ _
            · have : r ∈ without (without c.base.mulRows m) n := mem_without.2 ⟨mem_without.2 ⟨hr, e1⟩, e2⟩
              exact u3 r this (mul_of hw (List.mem_cons_of_mem _ this))
    · cases h

/-- Apply the passes in turn. -/
def replay : Circuit → List Pass → Option Circuit
  | c, [] => some c
  | c, p :: ps => (p.run c).bind fun d => replay d ps

theorem replay_same : ∀ {ps : List Pass} {c d : Circuit}, c.base.blocks = [] → replay c ps = some d → Same c d
  | [], c, d, _, h => by cases h; exact Same.refl c
  | p :: ps, c, d, hb, h => by
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    have := Pass.run_same hb he
    exact this.1.trans (replay_same this.2 h)

/-! ## What a circuit costs -/

/-- The terms of a form that shift their word. -/
def shifted (l : SlabLin) : Nat := (l.terms.filter fun t => !decide (t.2 = .id)).length

/-- The rows of each kind, blocks unrolled, and the shifted terms of AND rows and products. -/
structure Cost where
  mulRows : Nat
  andRows : Nat
  shiftedTerms : Nat
  shoutLookups : Nat
  deriving DecidableEq, Repr

def costOf (c : Circuit) : Cost where
  mulRows := c.base.mulRows.length
  andRows := c.base.allAndRows.length
  shiftedTerms := (c.base.allAndRows.map fun r => shifted r.a + shifted r.b + shifted r.c).sum +
    (c.base.mulRows.map fun m => shifted m.lhs + shifted m.rhs + shifted m.lo + shifted m.hi).sum
  shoutLookups := c.base.allShoutReads.length

/-- What each kind counts for. Whoever pays for a cheaper circuit chooses them. -/
structure Weights where
  mul : Nat
  and : Nat
  shifted : Nat
  shout : Nat
  deriving DecidableEq, Repr

def Cost.weigh (W : Weights) (k : Cost) : Nat := W.mul * k.mulRows + W.and * k.andRows + W.shifted * k.shiftedTerms + W.shout * k.shoutLookups

#assert_std_axioms sat_withRows rowForm_sat powForms_sat Kind.unique Kind.exists_ Src.form_zero substitution_holds tidy_same readOnce_same adds_sat Pass.run_same replay_same

end Dsig.Compiler.SlabSupercompile
