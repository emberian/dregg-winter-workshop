import Dsig.Compiler.SlabRun

/-!
# `Dsig.Compiler.SlabLinElim` — linear witness elimination

A slab circuit pays for every word it commits and every row it constrains, linear or not
(measured on persvati on a lifted sBPF path: about 0.38 µs per committed word and 0.35 µs per
row per lane). Lowerings commit many words that are GF(2)-linear functions of other words — a
frame copy `out = in`, a constant, `x = y ⊕ (z >>> 3)`, the output of a mux whose two arms are
one word — and spend a row asserting each. This pass removes them.

## The pass

A *substitution* `σ` (`Subst`) gives some words a linear form over other words. Applying it
(`applySubst`) writes each linear form of the circuit with every term on a substituted word
replaced by that word's form (shifted by the term's shift: `applyOp?`), cancels equal terms
(`norm`), and drops every AND row that has become `0 = 0` (`trivialRow`). A row that defined a
word becomes trivial exactly when the word's form is what the row says; a mux row whose two arms
are one word becomes linear once its sides are normalised, and is then a definition like any
other. A public word whose form is a plain copy of word `j` is published from `j`
(`pubMap`): a port that only copies another word is an alias, not a committed word. Afterwards
the substituted words are read by nothing, and `Circuit.compact` drops them from the witness.

`elimWith σ keep c` checks (`elimOk`) that the circuit has no uniform blocks, that `σ` gives no
form to a word in `keep`, to a call port or to a word of a witness-slice table, that every public
word it substitutes is a copy, and that every term on a substituted word can be rewritten.

* `elimWith_sound`: **for every** `σ` the check accepts, a satisfying witness `w` of the result
  gives the satisfying witness `σ.view w` of the input on the same public words (`σ.view w` is
  `w` with each substituted word set to its form's value). No property of `σ` beyond the check
  is needed: a wrong form only leaves its defining row in place.
* `elimWith_complete`: for a `σ` whose equations hold on every satisfying witness of the input
  (`Holds`), every satisfying witness of the input satisfies the result as it is.

`elimSubst keep c` finds `σ` (`build`: rows in order, each linear row solved for one word,
`resolve`: forms rewritten latest first so none reads a substituted word, `prune`: forms a
check would refuse are dropped). Its equations hold by construction: `elimSubst_holds`. So
`elim keep c := elimWith (elimSubst keep c) keep c` is sound and complete (`elim_sound`,
`elim_complete`), and `elimCompact` composes it with `Circuit.compact`, with the explicit
witness maps both ways (`elimCompact_sound`, `elimCompact_complete`).

What stays a word: public words that are not copies, `keep`, call ports, table slices, the
outputs of non-linear rows, and words read under a shift whose form has a shifted term (every
shift distributes over a sum, `SlabShiftOp.eval_xor`, but two shifts in a row are not one
`SlabShiftOp` in general, so `applyOp?` puts a shift only on unshifted terms).

The run order of the result is found again by `Circuit.schedule` on it and checked by
`Circuit.runOk`: substitution changes which rows define which words, so the old order does not
carry over, and the new one is checked like any other.
-/

namespace Dsig.Compiler.SlabLinElim

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabCall

set_option autoImplicit false

abbrev Term := Nat × SlabShiftOp

/-! ## Equal terms cancel -/

/-- `ts` with one copy of `t` removed if present, otherwise with `t` added. -/
def toggle (t : Term) : List Term → List Term
  | [] => [t]
  | u :: rest => if u = t then rest else u :: toggle t rest

/-- The linear form with equal terms cancelled in pairs. -/
def norm (l : SlabLin) : SlabLin :=
  ⟨l.constWord, l.terms.foldl (fun acc t => toggle t acc) []⟩

theorem termsXor_toggle (w : Nat → BitVec 64) (t : Term) :
    ∀ ts : List Term, termsXor w (toggle t ts) = t.2.eval (w t.1) ^^^ termsXor w ts
  | [] => by
    obtain ⟨i, op⟩ := t
    simp only [toggle, termsXor_cons, termsXor_nil]
  | u :: rest => by
    unfold toggle
    by_cases h : u = t
    · subst h
      obtain ⟨i, op⟩ := u
      simp only [↓reduceIte, termsXor_cons]
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    · simp only [h, ↓reduceIte]
      obtain ⟨i, op⟩ := u
      rw [termsXor_cons, termsXor_cons, termsXor_toggle w t rest]
      ac_rfl

theorem termsXor_foldl_toggle (w : Nat → BitVec 64) :
    ∀ (ys xs : List Term),
      termsXor w (ys.foldl (fun acc t => toggle t acc) xs) = termsXor w xs ^^^ termsXor w ys
  | [], xs => by simp [termsXor_nil]
  | y :: ys, xs => by
    rw [List.foldl_cons, termsXor_foldl_toggle w ys (toggle y xs), termsXor_toggle]
    obtain ⟨i, op⟩ := y
    rw [termsXor_cons]
    ac_rfl

theorem eval_norm (l : SlabLin) (w : Nat → BitVec 64) : (norm l).eval w = l.eval w := by
  rw [eval_eq, eval_eq]
  show l.constWord ^^^ termsXor w (l.terms.foldl (fun acc t => toggle t acc) []) = _
  rw [termsXor_foldl_toggle, termsXor_nil, BitVec.zero_xor]

/-! ## A shift applied to a form -/

/-- The form a copy names: `⟨0, [(j, id)]⟩` is word `j`. -/
def copyOf : SlabLin → Option Nat
  | ⟨c, [(j, .id)]⟩ => if c = 0#64 then some j else none
  | _ => none

theorem copyOf_eval {e : SlabLin} {j : Nat} (h : copyOf e = some j) (w : Nat → BitVec 64) :
    e.eval w = w j := by
  obtain ⟨c, ts⟩ := e
  rcases ts with _ | ⟨⟨j', op⟩, _ | ⟨_, _⟩⟩
  · simp [copyOf] at h
  · cases op <;> simp [copyOf] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    subst h2
    show 0#64 ^^^ w j' = w j'
    exact BitVec.zero_xor
  · simp [copyOf] at h

/-! Every shift is GF(2)-linear: each output bit is one input bit or zero. -/

theorem rotr_xor (x y : BitVec 64) (n : Nat) :
    (x ^^^ y).rotateRight n = x.rotateRight n ^^^ y.rotateRight n := by
  ext i hi; simp [BitVec.getElem_rotateRight]; split <;> simp
theorem rotr32_xor (x y : BitVec 32) (n : Nat) :
    (x ^^^ y).rotateRight n = x.rotateRight n ^^^ y.rotateRight n := by
  ext i hi; simp [BitVec.getElem_rotateRight]; split <;> simp
theorem extract_xor (x y : BitVec 64) (s l : Nat) :
    BitVec.extractLsb' s l (x ^^^ y) = BitVec.extractLsb' s l x ^^^ BitVec.extractLsb' s l y := by
  ext i hi; simp
theorem append_xor (a b : BitVec 32) (c d : BitVec 32) :
    (a ^^^ c).append (b ^^^ d) = a.append b ^^^ c.append d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  show ((a ^^^ c) ++ (b ^^^ d)).getLsbD i = ((a ++ b) ^^^ (c ++ d)).getLsbD i
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_xor]
  split <;> rfl
theorem append_xor' (a b : BitVec 32) (c d : BitVec 32) :
    (a ^^^ c) ++ (b ^^^ d) = (a ++ b) ^^^ (c ++ d) :=
  append_xor a b c d
theorem shl_xor (a b : BitVec 64) (n : Nat) : (a ^^^ b) <<< n = a <<< n ^^^ b <<< n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor]
  cases decide (i < n) <;> cases decide (i < 64) <;> simp
theorem shr_xor (a b : BitVec 64) (n : Nat) : (a ^^^ b) >>> n = a >>> n ^^^ b >>> n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
theorem sar_xor (a b : BitVec 64) (n : Nat) :
    (a ^^^ b).sshiftRight n = a.sshiftRight n ^^^ b.sshiftRight n :=
  BitVec.sshiftRight_xor_distrib a b n
theorem shl32_xor (a b : BitVec 32) (n : Nat) : (a ^^^ b) <<< n = a <<< n ^^^ b <<< n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor]
  cases decide (i < n) <;> cases decide (i < 32) <;> simp
theorem shr32_xor (a b : BitVec 32) (n : Nat) : (a ^^^ b) >>> n = a >>> n ^^^ b >>> n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
theorem SlabShiftOp.eval_xor (op : SlabShiftOp) (a b : BitVec 64) :
    op.eval (a ^^^ b) = op.eval a ^^^ op.eval b := by
  cases op with
  | id => rfl
  | sll s => simp only [SlabShiftOp.eval]; split <;> simp [shl_xor]
  | srl s => simp only [SlabShiftOp.eval]; split <;> simp [shr_xor]
  | sar s => simp only [SlabShiftOp.eval]; exact sar_xor a b _
  | rotr32 s => simp only [SlabShiftOp.eval]; rw [extract_xor, extract_xor, rotr32_xor, rotr32_xor, append_xor]
  | rotr64 s => exact rotr_xor a b _
  | sll32 s => simp only [SlabShiftOp.eval]; split <;> simp [extract_xor, shl32_xor, append_xor']
  | srl32 s => simp only [SlabShiftOp.eval]; split <;> simp [extract_xor, shr32_xor, append_xor']
  | sll16 s =>
    by_cases hs : s.toNat < 16
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_xor, SlabShiftOp.sll16_getLsbD s hs _ i hi]
      cases decide (s.toNat ≤ i % 16) <;> simp
    · simp only [SlabShiftOp.eval, show s.toNat ≥ 16 by omega, ↓reduceIte, BitVec.zero_xor]

theorem SlabShiftOp.eval_zero (op : SlabShiftOp) : op.eval 0#64 = 0#64 := by
  have h := SlabShiftOp.eval_xor op 0#64 0#64
  rwa [BitVec.xor_self, BitVec.xor_self] at h

/-- Each unshifted term of a list put under `op`. -/
def shiftTerms (op : SlabShiftOp) : List Term → Option (List Term)
  | [] => some []
  | (j, o) :: ts =>
    if o = .id then (shiftTerms op ts).map ((j, op) :: ·) else none

theorem shiftTerms_eval {op : SlabShiftOp} (w : Nat → BitVec 64) :
    ∀ {ts ts' : List Term}, shiftTerms op ts = some ts' →
      termsXor w ts' = op.eval (termsXor w ts)
  | [], ts', h => by
    simp only [shiftTerms, Option.some.injEq] at h
    subst h
    rw [termsXor_nil, SlabShiftOp.eval_zero]
  | (j, o) :: ts, ts', h => by
    simp only [shiftTerms] at h
    split at h
    · rename_i ho
      subst ho
      cases hr : shiftTerms op ts with
      | none => simp [hr] at h
      | some rs =>
        simp only [hr, Option.map_some, Option.some.injEq] at h
        subst h
        rw [termsXor_cons, termsXor_cons, shiftTerms_eval w hr, SlabShiftOp.eval_xor]
        rfl
    · cases h

/-- `op` applied to the value of `e`, as one form: every shift distributes over a form whose
terms are unshifted (`SlabShiftOp.eval_xor`); a form with a shifted term only unshifted. -/
def applyOp? (op : SlabShiftOp) (e : SlabLin) : Option SlabLin :=
  match op with
  | .id => some e
  | _ => (shiftTerms op e.terms).map fun ts => ⟨op.eval e.constWord, ts⟩

theorem applyOp?_eval {op : SlabShiftOp} {e l : SlabLin} (h : applyOp? op e = some l)
    (w : Nat → BitVec 64) : l.eval w = op.eval (e.eval w) := by
  unfold applyOp? at h
  split at h
  · cases h
    rfl
  · cases hs : shiftTerms op e.terms with
    | none => simp [hs] at h
    | some ts =>
      simp only [hs, Option.map_some, Option.some.injEq] at h
      subst h
      rw [eval_eq, eval_eq e, shiftTerms_eval w hs, SlabShiftOp.eval_xor]

/-! ## Substitutions -/

/-- Entry `i` is the form word `i` is replaced by, if any. -/
abbrev Subst := Array (Option SlabLin)

def Subst.get (σ : Subst) (i : Nat) : Option SlabLin := σ.getD i none

/-- `w` with each substituted word set to its form's value under `w`. -/
def Subst.view (σ : Subst) (w : Nat → BitVec 64) (i : Nat) : BitVec 64 :=
  match σ.get i with
  | some e => e.eval w
  | none => w i

theorem Subst.view_none {σ : Subst} {i : Nat} (h : σ.get i = none) (w : Nat → BitVec 64) :
    σ.view w i = w i := by
  simp [Subst.view, h]

theorem Subst.view_some {σ : Subst} {i : Nat} {e : SlabLin} (h : σ.get i = some e)
    (w : Nat → BitVec 64) : σ.view w i = e.eval w := by
  simp [Subst.view, h]

theorem Subst.get_set (σ : Subst) (x i : Nat) (v : Option SlabLin) {e : SlabLin}
    (h : Subst.get (σ.set! x v) i = some e) : (i = x ∧ v = some e) ∨ σ.get i = some e := by
  unfold Subst.get at h ⊢
  simp only [Array.getD_eq_getD_getElem?, Array.set!, Array.getElem?_setIfInBounds] at h ⊢
  by_cases hx : x = i
  · subst hx
    by_cases hl : x < σ.size
    · simp [hl] at h
      exact .inl ⟨rfl, h⟩
    · simp [hl] at h
  · simp [hx] at h
    exact .inr h

/-- The equations of `σ` hold at `w`. -/
def HoldsAt (σ : Subst) (w : Nat → BitVec 64) : Prop :=
  ∀ i e, σ.get i = some e → e.eval w = w i

theorem view_eq {σ : Subst} {w : Nat → BitVec 64} (h : HoldsAt σ w) : σ.view w = w := by
  funext i
  cases hg : σ.get i with
  | none => exact Subst.view_none hg w
  | some e => rw [Subst.view_some hg, h i e hg]

theorem HoldsAt.set {σ : Subst} {w : Nat → BitVec 64} (h : HoldsAt σ w) {x : Nat} {e : SlabLin}
    (he : e.eval w = w x) : HoldsAt (σ.set! x (some e)) w := by
  intro i e' hg
  rcases Subst.get_set σ x i _ hg with ⟨rfl, hv⟩ | hg'
  · have := Option.some.inj hv
    subst this
    exact he
  · exact h i e' hg'

theorem HoldsAt.clear {σ : Subst} {w : Nat → BitVec 64} (h : HoldsAt σ w) (x : Nat) :
    HoldsAt (σ.set! x none) w := by
  intro i e' hg
  cases Subst.get_set σ x i none hg with
  | inl h1 => exact absurd h1.2 (by simp)
  | inr h1 => exact h i e' h1

/-- A term can be rewritten: its word has no form, or its shift applies to the form. -/
def termOk (σ : Subst) (t : Term) : Bool :=
  match σ.get t.1 with
  | some e => (applyOp? t.2 e).isSome
  | none => true

def linOk (σ : Subst) (l : SlabLin) : Bool := l.terms.all (termOk σ)

def substTerms (σ : Subst) : List Term → SlabLin
  | [] => ⟨0#64, []⟩
  | t :: ts =>
    let r := substTerms σ ts
    match σ.get t.1 with
    | some e =>
      match applyOp? t.2 e with
      | some l => ⟨l.constWord ^^^ r.constWord, l.terms ++ r.terms⟩
      | none => ⟨r.constWord, t :: r.terms⟩
    | none => ⟨r.constWord, t :: r.terms⟩

/-- Every term on a substituted word replaced by its form, equal terms cancelled. -/
def substLin (σ : Subst) (l : SlabLin) : SlabLin :=
  let r := substTerms σ l.terms
  norm ⟨l.constWord ^^^ r.constWord, r.terms⟩

theorem substTerms_eval (σ : Subst) (w : Nat → BitVec 64) :
    ∀ ts : List Term, (∀ t ∈ ts, termOk σ t = true) →
      (substTerms σ ts).constWord ^^^ termsXor w (substTerms σ ts).terms =
        termsXor (σ.view w) ts
  | [], _ => by simp [substTerms, termsXor_nil]
  | (i, op) :: ts, hok => by
    have ih := substTerms_eval σ w ts fun t ht => hok t (List.mem_cons_of_mem _ ht)
    have h0 := hok (i, op) List.mem_cons_self
    simp only [substTerms]
    cases hg : σ.get i with
    | none =>
      simp only []
      rw [termsXor_cons, termsXor_cons, ← ih, Subst.view_none hg]
      ac_rfl
    | some e =>
      cases ha : applyOp? op e with
      | none => simp [termOk, hg, ha] at h0
      | some l =>
        simp only [ha]
        rw [termsXor_append, termsXor_cons, ← ih, Subst.view_some hg, ← applyOp?_eval ha w,
          eval_eq l]
        ac_rfl

theorem substLin_eval {σ : Subst} {l : SlabLin} (hok : linOk σ l = true) (w : Nat → BitVec 64) :
    (substLin σ l).eval w = l.eval (σ.view w) := by
  unfold substLin
  rw [eval_norm, eval_eq, eval_eq l]
  have := substTerms_eval σ w l.terms (List.all_eq_true.1 hok)
  show (l.constWord ^^^ (substTerms σ l.terms).constWord) ^^^ termsXor w (substTerms σ l.terms).terms = _
  rw [BitVec.xor_assoc, this]

/-! ## Rows -/

/-- The linear form a row says is zero, when one side is the constant `0` or all ones. -/
def linPart (r : SlabAndRow) : Option SlabLin :=
  if r.a.terms.isEmpty then
    if r.a.constWord = 0#64 then some r.c
    else if r.a.constWord = BitVec.allOnes 64 then some (r.b.xor r.c) else none
  else if r.b.terms.isEmpty then
    if r.b.constWord = 0#64 then some r.c
    else if r.b.constWord = BitVec.allOnes 64 then some (r.a.xor r.c) else none
  else none

theorem eval_of_terms_nil {l : SlabLin} (h : l.terms.isEmpty = true) (w : Nat → BitVec 64) :
    l.eval w = l.constWord := by
  rw [eval_eq, List.isEmpty_iff.1 h, termsXor_nil, BitVec.xor_zero]

theorem linPart_sat {r : SlabAndRow} {L : SlabLin} (h : linPart r = some L) (w : Nat → BitVec 64) :
    r.Sat w ↔ L.eval w = 0#64 := by
  unfold linPart at h
  unfold SlabAndRow.Sat
  split at h
  · rename_i ha
    rw [eval_of_terms_nil ha]
    split at h
    · rename_i h0
      cases h
      rw [h0, BitVec.zero_and, BitVec.zero_xor]
    · split at h
      · rename_i h1
        cases h
        rw [h1, BitVec.allOnes_and, eval_xor]
      · cases h
  · split at h
    · rename_i hb
      rw [eval_of_terms_nil hb]
      split at h
      · rename_i h0
        cases h
        rw [h0, BitVec.and_zero, BitVec.zero_xor]
      · split at h
        · rename_i h1
          cases h
          rw [h1, BitVec.and_allOnes, eval_xor]
        · cases h
    · cases h

/-- A row that says `0 = 0`. -/
def trivialRow (r : SlabAndRow) : Bool :=
  match linPart r with
  | some L => L.terms.isEmpty && L.constWord == 0#64
  | none => false

theorem trivialRow_sat {r : SlabAndRow} (h : trivialRow r = true) (w : Nat → BitVec 64) :
    r.Sat w := by
  unfold trivialRow at h
  split at h
  · rename_i L hL
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [linPart_sat hL, eval_of_terms_nil h.1, h.2]
  · cases h

def substRow (σ : Subst) (r : SlabAndRow) : SlabAndRow :=
  ⟨substLin σ r.a, substLin σ r.b, substLin σ r.c⟩

def rowOk (σ : Subst) (r : SlabAndRow) : Bool := linOk σ r.a && linOk σ r.b && linOk σ r.c

theorem substRow_sat {σ : Subst} {r : SlabAndRow} (hok : rowOk σ r = true) (w : Nat → BitVec 64) :
    (substRow σ r).Sat w ↔ r.Sat (σ.view w) := by
  simp only [rowOk, Bool.and_eq_true] at hok
  simp only [SlabAndRow.Sat, substRow, substLin_eval hok.1.1, substLin_eval hok.1.2,
    substLin_eval hok.2]

def substMul (σ : Subst) (r : SlabMul64Row) : SlabMul64Row :=
  ⟨substLin σ r.lhs, substLin σ r.rhs, substLin σ r.lo, substLin σ r.hi⟩

def mulOk (σ : Subst) (r : SlabMul64Row) : Bool :=
  linOk σ r.lhs && linOk σ r.rhs && linOk σ r.lo && linOk σ r.hi

theorem substMul_sat {σ : Subst} {r : SlabMul64Row} (hok : mulOk σ r = true)
    (w : Nat → BitVec 64) : (substMul σ r).Sat w ↔ r.Sat (σ.view w) := by
  simp only [mulOk, Bool.and_eq_true] at hok
  simp only [SlabMul64Row.Sat, substMul, substLin_eval hok.1.1.1, substLin_eval hok.1.1.2,
    substLin_eval hok.1.2, substLin_eval hok.2]

def substRead (σ : Subst) (rd : ShoutReadRow) : ShoutReadRow :=
  ⟨rd.tableId, substLin σ rd.addr, rd.vals.map (substLin σ)⟩

def readOk (σ : Subst) (rd : ShoutReadRow) : Bool := linOk σ rd.addr && rd.vals.all (linOk σ)

/-- A table entry reads the same under `σ.view w` and `w` when `σ` substitutes none of the
table's words. -/
theorem entry_view {σ : Subst} {d : ShoutTableDecl} (hd : ∀ i ∈ tableWords d, σ.get i = none)
    (w : Nat → BitVec 64) {a j : Nat} (ha : a < 2 ^ d.addrBits) (hj : j < d.tupleWords) :
    d.entryWord (σ.view w) a j = d.entryWord w a j := by
  obtain ⟨ab, tw, src⟩ := d
  cases src with
  | publicTable rows => rfl
  | witnessSlice off =>
    show σ.view w (off + a * tw + j) = w (off + a * tw + j)
    apply Subst.view_none
    apply hd
    simp only [tableWords, List.mem_map, List.mem_range]
    exact ⟨a * tw + j, entry_lt ha hj, by omega⟩

theorem substRead_sat {σ : Subst} {tables : List ShoutTableDecl} {rd : ShoutReadRow}
    (hok : readOk σ rd = true) (htab : ∀ t ∈ tables, ∀ i ∈ tableWords t, σ.get i = none)
    (w : Nat → BitVec 64) : (substRead σ rd).Sat tables w ↔ rd.Sat tables (σ.view w) := by
  simp only [readOk, Bool.and_eq_true, List.all_eq_true] at hok
  have ha : (substLin σ rd.addr).eval w = rd.addr.eval (σ.view w) := substLin_eval hok.1 w
  unfold ShoutReadRow.Sat
  simp only [substRead, List.length_map, List.getElem_map, ha]
  constructor
  · rintro ⟨d, hd, hlen, hlt, hval⟩
    refine ⟨d, hd, hlen, hlt, fun j hj => ?_⟩
    have hv := hval j (by simpa using hj)
    rw [substLin_eval (hok.2 _ (List.getElem_mem hj))] at hv
    rw [hv, entry_view (htab d (List.mem_of_getElem? hd)) w hlt (by omega)]
  · rintro ⟨d, hd, hlen, hlt, hval⟩
    refine ⟨d, hd, hlen, hlt, fun j hj => ?_⟩
    have hj' : j < rd.vals.length := by simpa using hj
    rw [substLin_eval (hok.2 _ (List.getElem_mem hj')), hval j hj',
      entry_view (htab d (List.mem_of_getElem? hd)) w hlt (by omega)]

/-! ## Public words -/

/-- A public word may be substituted only by a copy, and is then published from the copied word. -/
def pubOk (σ : Subst) (i : Nat) : Bool :=
  match σ.get i with
  | some e => (copyOf e).isSome
  | none => true

def pubMap (σ : Subst) (i : Nat) : Nat :=
  match σ.get i with
  | some e => (copyOf e).getD i
  | none => i

theorem view_pub {σ : Subst} {i : Nat} (h : pubOk σ i = true) (w : Nat → BitVec 64) :
    σ.view w i = w (pubMap σ i) := by
  unfold pubOk at h
  unfold pubMap
  cases hg : σ.get i with
  | none => exact Subst.view_none hg w
  | some e =>
    rw [hg] at h
    simp only [] at h
    cases hc : copyOf e with
    | none => simp [hc] at h
    | some j => rw [Subst.view_some hg, copyOf_eval hc]; simp [hc]

/-! ## The pass, checked -/

/-- Every word a call port names. -/
def callWords (c : Circuit) : List Nat :=
  c.calls.flatMap fun b => b.families.flatMap fun f =>
    (List.range f.count).flatMap fun r => f.inWords r ++ f.outWords r

/-- Words that stay as they are: `keep`, call ports, words of witness-slice tables. -/
def fixedWords (keep : List Nat) (c : Circuit) : List Nat :=
  keep ++ callWords c ++ c.base.shoutTables.flatMap tableWords

def elimOk (σ : Subst) (keep : List Nat) (c : Circuit) : Bool :=
  c.base.blocks.isEmpty &&
  (fixedWords keep c).all (fun i => (σ.get i).isNone) &&
  c.base.pubIoWords.all (pubOk σ) &&
  c.base.andRows.all (rowOk σ) && c.base.mulRows.all (mulOk σ) &&
  c.base.shoutReads.all (readOk σ)

def applySubst (σ : Subst) (c : Circuit) : Circuit where
  base :=
    { c.base with
      pubIoWords := c.base.pubIoWords.map (pubMap σ)
      andRows := (c.base.andRows.map (substRow σ)).filter fun r => !trivialRow r
      mulRows := c.base.mulRows.map (substMul σ)
      shoutReads := c.base.shoutReads.map (substRead σ) }
  calls := c.calls

/-- Substitute `σ` into `c`, when `elimOk` accepts it. -/
def elimWith (σ : Subst) (keep : List Nat) (c : Circuit) : Option Circuit :=
  if elimOk σ keep c then some (applySubst σ c) else none

structure ElimFacts (σ : Subst) (keep : List Nat) (c : Circuit) : Prop where
  blocks : c.base.blocks = []
  fixed : ∀ i ∈ fixedWords keep c, σ.get i = none
  pub : ∀ i ∈ c.base.pubIoWords, pubOk σ i = true
  rows : ∀ r ∈ c.base.andRows, rowOk σ r = true
  muls : ∀ r ∈ c.base.mulRows, mulOk σ r = true
  reads : ∀ rd ∈ c.base.shoutReads, readOk σ rd = true

theorem elimOk_facts {σ : Subst} {keep : List Nat} {c : Circuit} (h : elimOk σ keep c = true) :
    ElimFacts σ keep c := by
  unfold elimOk at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨hb, hf⟩, hp⟩, hr⟩, hm⟩, hd⟩ := h
  exact ⟨hb, hf, hp, hr, hm, hd⟩

theorem ElimFacts.tables {σ : Subst} {keep : List Nat} {c : Circuit} (h : ElimFacts σ keep c) :
    ∀ t ∈ c.base.shoutTables, ∀ i ∈ tableWords t, σ.get i = none := fun t ht i hi =>
  h.fixed i (memR (List.mem_flatMap.2 ⟨t, ht, hi⟩))

theorem ElimFacts.ports {σ : Subst} {keep : List Nat} {c : Circuit} (h : ElimFacts σ keep c)
    {b : CallBlock} (hb : b ∈ c.calls) {f : Family} (hf : f ∈ b.families) {r : Nat}
    (hr : r < f.count) : ∀ i ∈ f.inWords r ++ f.outWords r, σ.get i = none := fun i hi =>
  h.fixed i (memL (memR (List.mem_flatMap.2 ⟨b, hb, List.mem_flatMap.2 ⟨f, hf,
    List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, hi⟩⟩⟩)))

/-- **Elimination is a backward simulation**, for every `σ` the check accepts: a satisfying
witness `w` of the result gives the satisfying witness `σ.view w` of the input, equal to `w` on
every word `σ` does not substitute. Who discharges `h`: the emitter, which writes the result
only when `elimWith` returns it. -/
theorem elimWith_sound {σ : Subst} {keep : List Nat} {c c' : Circuit}
    (h : elimWith σ keep c = some c') (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (hs : c'.Sat pubIo w) :
    c.Sat pubIo (σ.view w) ∧ ∀ i, σ.get i = none → σ.view w i = w i := by
  refine ⟨?_, fun i hi => Subst.view_none hi w⟩
  unfold elimWith at h
  by_cases hok : elimOk σ keep c = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    have F := elimOk_facts hok
    obtain ⟨⟨hlen, hpub, hand, hmul, hreads⟩, hcalls⟩ := hs
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa [applySubst] using hlen
    · intro k hk hkw
      have hkw' : k < (c.base.pubIoWords.map (pubMap σ)).length := by simpa using hkw
      have := hpub k hk (by simpa [applySubst] using hkw)
      simp only [applySubst, List.getElem_map] at this
      rw [view_pub (F.pub _ (List.getElem_mem hkw)) w, this]
    · intro r hr
      have hr' : r ∈ c.base.andRows := by simpa [SlabCircuit.allAndRows, F.blocks] using hr
      rw [← substRow_sat (F.rows r hr') w]
      by_cases ht : trivialRow (substRow σ r) = true
      · exact trivialRow_sat ht w
      · apply hand
        simp only [applySubst, SlabCircuit.allAndRows, F.blocks, List.flatMap_nil,
          List.nil_append]
        exact List.mem_filter.2 ⟨List.mem_map.2 ⟨r, hr', rfl⟩, by simpa using ht⟩
    · intro r hr
      rw [← substMul_sat (F.muls r hr) w]
      exact hmul _ (List.mem_map.2 ⟨r, hr, rfl⟩)
    · intro rd hrd
      have hrd' : rd ∈ c.base.shoutReads := by simpa [SlabCircuit.allShoutReads, F.blocks] using hrd
      rw [← substRead_sat (F.reads rd hrd') F.tables w]
      apply hreads
      simp only [applySubst, SlabCircuit.allShoutReads, F.blocks, List.flatMap_nil,
        List.nil_append]
      exact List.mem_map.2 ⟨rd, hrd', rfl⟩
    · intro b hb f hf r hr
      have hp := F.ports hb hf hr
      have e1 : (f.inWords r).map (σ.view w) = (f.inWords r).map w :=
        List.map_congr_left fun i hi => Subst.view_none (hp i (List.mem_append.2 (.inl hi))) w
      have e2 : (f.outWords r).map (σ.view w) = (f.outWords r).map w :=
        List.map_congr_left fun i hi => Subst.view_none (hp i (List.mem_append.2 (.inr hi))) w
      rw [e1, e2]
      exact hcalls b hb f hf r hr
  · simp [hok] at h

theorem elimWith_carries {σ : Subst} {keep : List Nat} {c c' : Circuit}
    (h : elimWith σ keep c = some c') (pubIo : List (BitVec 64)) (Spec : Prop)
    (hspec : ∀ w, c.Sat pubIo w → Spec) (w : Nat → BitVec 64) (hs : c'.Sat pubIo w) : Spec :=
  hspec _ (elimWith_sound h pubIo w hs).1

/-- The equations of `σ` hold on every satisfying witness of `c`. -/
def Holds (σ : Subst) (c : Circuit) : Prop :=
  ∀ pubIo w, c.Sat pubIo w → HoldsAt σ w

/-- **Elimination is complete** for a `σ` whose equations follow from `c`: every satisfying
witness of `c` satisfies the result as it is. -/
theorem elimWith_complete {σ : Subst} {keep : List Nat} {c c' : Circuit}
    (h : elimWith σ keep c = some c') (hh : Holds σ c) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hs : c.Sat pubIo w) : c'.Sat pubIo w := by
  have hv := view_eq (hh pubIo w hs)
  unfold elimWith at h
  by_cases hok : elimOk σ keep c = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    have F := elimOk_facts hok
    obtain ⟨⟨hlen, hpub, hand, hmul, hreads⟩, hcalls⟩ := hs
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hcalls⟩
    · simpa [applySubst] using hlen
    · intro k hk hkw
      have hkw' : k < c.base.pubIoWords.length := by simpa [applySubst] using hkw
      simp only [applySubst, List.getElem_map]
      rw [← view_pub (F.pub _ (List.getElem_mem hkw')) w, hv]
      exact hpub k hk hkw'
    · intro r' hr'
      have hr'' : r' ∈ (c.base.andRows.map (substRow σ)).filter fun r => !trivialRow r := by
        simpa [applySubst, SlabCircuit.allAndRows, F.blocks] using hr'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hr'').1
      rw [substRow_sat (F.rows r hr) w, hv]
      exact hand r (by simpa [SlabCircuit.allAndRows, F.blocks] using hr)
    · intro r' hr'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (show r' ∈ c.base.mulRows.map (substMul σ) from hr')
      rw [substMul_sat (F.muls r hr) w, hv]
      exact hmul r hr
    · intro rd' hrd'
      have hrd'' : rd' ∈ c.base.shoutReads.map (substRead σ) := by
        simpa [applySubst, SlabCircuit.allShoutReads, F.blocks] using hrd'
      obtain ⟨rd, hrd, rfl⟩ := List.mem_map.1 hrd''
      rw [show (applySubst σ c).base.shoutTables = c.base.shoutTables from rfl,
        substRead_sat (F.reads rd hrd) F.tables w, hv]
      exact hreads rd (by simpa [SlabCircuit.allShoutReads, F.blocks] using hrd)
  · simp [hok] at h

/-! ## Finding the substitution -/

/-- `L = 0` solved for word `x`, when `x` occurs once in `L`, unshifted. -/
def solveFor (x : Nat) (L : SlabLin) : Option SlabLin :=
  if (L.terms.filter fun t => t.1 == x) == [(x, SlabShiftOp.id)] then some (dropWord x L) else none

theorem solveFor_eval {x : Nat} {L e : SlabLin} (h : solveFor x L = some e) {w : Nat → BitVec 64}
    (hL : L.eval w = 0#64) : e.eval w = w x := by
  unfold solveFor at h
  split at h
  · rename_i hf
    cases h
    have hf' : (L.terms.filter fun t => t.1 == x) = [(x, SlabShiftOp.id)] := by simpa using hf
    have hc : L.eval w = (dropWord x L).eval w ^^^ w x := by
      rw [eval_eq, eval_eq, termsXor_split w (fun t => t.1 == x) L.terms, hf', termsXor_cons,
        termsXor_nil]
      show L.constWord ^^^ ((w x ^^^ 0#64) ^^^ termsXor w (L.terms.filter fun t => !(t.1 == x))) =
        (L.constWord ^^^ termsXor w (L.terms.filter fun t => !(t.1 == x))) ^^^ w x
      rw [BitVec.xor_zero]
      ac_rfl
    rw [hc] at hL
    exact (BitVec.xor_eq_zero_iff.1 hL)
  · cases h

/-- What the search may solve for: `strict` words never, `port` words only as a copy, words
some form reads `shifted` only by a form whose terms are unshifted. Indices past an array are
strict. -/
structure Plan where
  strict : Array Bool
  port : Array Bool
  shifted : Array Bool

/-- The word a linear row is solved for: among the eligible words, the highest-numbered word
that is not a port, else the highest-numbered port (lowerings number a word after the words it
is computed from, so this keeps inputs and solves for what was derived from them). Untrusted:
`step` checks the choice with `solveFor`. -/
def pick (P : Plan) (σ : Subst) (L : SlabLin) : Option Nat :=
  let eligible (t : Term) : Bool :=
    t.2 == .id && !P.strict.getD t.1 true && (σ.get t.1).isNone &&
      match solveFor t.1 L with
      | some e =>
        let cp := (copyOf e).isSome
        !(P.port.getD t.1 false && !cp) &&
          !(P.shifted.getD t.1 false && !e.terms.all (·.2 == .id))
      | none => false
  let best (ports : Bool) : Option Nat := L.terms.foldl (fun acc t =>
    if P.port.getD t.1 false == ports && eligible t then
      match acc with
      | some b => some (max b t.1)
      | none => some t.1
    else acc) none
  (best false).orElse fun _ => best true

/-- Substitute while a substituted word remains, at most `n` times. -/
def reduce (σ : Subst) (L : SlabLin) : Nat → SlabLin
  | 0 => L
  | n + 1 =>
    if linOk σ L && L.terms.any (fun t => (σ.get t.1).isSome) then reduce σ (substLin σ L) n
    else L

theorem reduce_eval {σ : Subst} {w : Nat → BitVec 64} (h : HoldsAt σ w) :
    ∀ (n : Nat) (L : SlabLin), (reduce σ L n).eval w = L.eval w
  | 0, _ => rfl
  | n + 1, L => by
    unfold reduce
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      rw [reduce_eval h n, substLin_eval hc.1, view_eq h]
    · rfl

/-- One row: if it is linear once substituted, solve it for one word. The definitions so far
are `σ`; `order` lists the solved words, latest first. -/
def step (P : Plan) (st : Subst × List Nat) (r : SlabAndRow) : Subst × List Nat :=
  let (σ, order) := st
  if rowOk σ r then
    match linPart (substRow σ r) with
    | some L0 =>
      let L := reduce σ L0 8
      match pick P σ L with
      | some x =>
        match solveFor x L with
        | some e => (σ.set! x (some e), x :: order)
        | none => st
      | none => st
    | none => st
  else st

theorem step_holds (P : Plan) {w : Nat → BitVec 64} (st : Subst × List Nat) (r : SlabAndRow)
    (hr : r.Sat w) (h : HoldsAt st.1 w) : HoldsAt (step P st r).1 w := by
  obtain ⟨σ, order⟩ := st
  unfold step
  simp only []
  split
  · rename_i hok
    split
    · rename_i L0 hL0
      have hz : (reduce σ L0 8).eval w = 0#64 := by
        rw [reduce_eval h, ← linPart_sat hL0, substRow_sat hok, view_eq h]
        exact hr
      split
      · rename_i x _
        split
        · rename_i e he
          exact h.set (solveFor_eval he hz)
        · exact h
      · exact h
    · exact h
  · exact h

def build (P : Plan) (σ0 : Subst) (rows : List SlabAndRow) : Subst × List Nat :=
  rows.foldl (step P) (σ0, [])

theorem foldl_step_holds (P : Plan) {w : Nat → BitVec 64} :
    ∀ (rows : List SlabAndRow) (st : Subst × List Nat), (∀ r ∈ rows, r.Sat w) →
      HoldsAt st.1 w → HoldsAt (rows.foldl (step P) st).1 w
  | [], _, _, h => h
  | r :: rows, st, hr, h =>
    foldl_step_holds P rows _ (fun r' h' => hr r' (List.mem_cons_of_mem _ h'))
      (step_holds P st r (hr r List.mem_cons_self) h)

/-- Rewrite each solved word's form with the later ones, latest first, so that no form reads a
solved word. -/
def resolve (σ : Subst) (order : List Nat) : Subst :=
  order.foldl (fun σ x =>
    match σ.get x with
    | some e => if linOk σ e then σ.set! x (some (substLin σ e)) else σ
    | none => σ) σ

theorem resolve_holds {w : Nat → BitVec 64} :
    ∀ (order : List Nat) (σ : Subst), HoldsAt σ w → HoldsAt (resolve σ order) w
  | [], _, h => h
  | x :: order, σ, h => by
    unfold resolve
    rw [List.foldl_cons]
    apply resolve_holds order
    split
    · rename_i e hg
      split
      · rename_i hok
        exact h.set (by rw [substLin_eval hok, view_eq h]; exact h x e hg)
      · exact h
    · exact h

/-- The words whose form a check would refuse: a public word with a form that is not a copy,
or a word some term reads under a shift that does not apply to its form. -/
def refused (σ : Subst) (c : Circuit) : List Nat :=
  let lins : List SlabLin :=
    c.base.andRows.flatMap (fun r => [r.a, r.b, r.c]) ++
    c.base.mulRows.flatMap (fun r => [r.lhs, r.rhs, r.lo, r.hi]) ++
    c.base.shoutReads.flatMap (fun rd => rd.addr :: rd.vals)
  c.base.pubIoWords.filter (fun i => !pubOk σ i) ++
    lins.flatMap fun l => (l.terms.filter fun t => !termOk σ t).map (·.1)

/-- `σ` without the forms of `xs`. -/
def prune (σ : Subst) (xs : List Nat) : Subst := xs.foldl (fun σ x => σ.set! x none) σ

theorem prune_holds {w : Nat → BitVec 64} :
    ∀ (xs : List Nat) (σ : Subst), HoldsAt σ w → HoldsAt (prune σ xs) w
  | [], _, h => h
  | x :: xs, σ, h => by
    unfold prune
    rw [List.foldl_cons]
    exact prune_holds xs _ (h.clear x)

/-- The words a circuit reads under a shift. -/
def shiftedWords (c : Circuit) : List Nat :=
  let lins : List SlabLin :=
    c.base.andRows.flatMap (fun r => [r.a, r.b, r.c]) ++
    c.base.mulRows.flatMap (fun r => [r.lhs, r.rhs, r.lo, r.hi]) ++
    c.base.shoutReads.flatMap (fun rd => rd.addr :: rd.vals)
  lins.flatMap fun l => (l.terms.filter fun t => t.2 != .id).map (·.1)

def marks (n : Nat) (xs : List Nat) : Array Bool :=
  xs.foldl (fun (m : Array Bool) i => m.set! i true) (Array.replicate n false)

def plan (keep : List Nat) (c : Circuit) : Plan where
  strict := marks c.base.numWords (fixedWords keep c)
  port := marks c.base.numWords c.base.pubIoWords
  shifted := marks c.base.numWords (shiftedWords c)

/-- The substitution the pass applies. -/
def elimSubst (keep : List Nat) (c : Circuit) : Subst :=
  let (σ, order) := build (plan keep c) (Array.replicate c.base.numWords none) c.base.andRows
  let σ := resolve σ order
  prune σ (refused σ c)

theorem HoldsAt.empty (n : Nat) (w : Nat → BitVec 64) :
    HoldsAt (Array.replicate n (none : Option SlabLin)) w := by
  intro i e h
  unfold Subst.get at h
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h
  split at h <;> simp at h

/-- **The substitution's equations hold** on every satisfying witness of the circuit. -/
theorem elimSubst_holds (keep : List Nat) (c : Circuit) : Holds (elimSubst keep c) c := by
  intro pubIo w hs
  have hrows : ∀ r ∈ c.base.andRows, r.Sat w := fun r hr => hs.1.2.2.1 r (List.mem_append.2 (.inr hr))
  unfold elimSubst build
  simp only []
  exact prune_holds _ _ (resolve_holds _ _
    (foldl_step_holds _ c.base.andRows _ hrows (HoldsAt.empty _ w)))

/-- **Linear witness elimination.** -/
def elim (keep : List Nat) (c : Circuit) : Option Circuit :=
  elimWith (elimSubst keep c) keep c

theorem elim_sound {keep : List Nat} {c c' : Circuit} (h : elim keep c = some c')
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (hs : c'.Sat pubIo w) :
    c.Sat pubIo ((elimSubst keep c).view w) :=
  (elimWith_sound h pubIo w hs).1

theorem elim_complete {keep : List Nat} {c c' : Circuit} (h : elim keep c = some c')
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (hs : c.Sat pubIo w) : c'.Sat pubIo w :=
  elimWith_complete h (elimSubst_holds keep c) pubIo w hs

/-! ## Elimination, then compaction -/

/-- Eliminate, then drop the words nothing reads. Returns the circuit and, for each of its
words, the word of `c` it is (`keep` of the compaction). -/
def elimCompact (keep : List Nat) (c : Circuit) : Option (Circuit × Array Nat) := do
  let c1 ← elim keep c
  let c2 ← c1.compact
  pure (c2, c1.keep)

/-- The witness of `c` a satisfying witness `w` of `elimCompact keep c` gives: `w` read through
the compaction's ranks, then each eliminated word set to its form. -/
def elimCompactView (keep : List Nat) (c : Circuit) (w : Nat → BitVec 64) : Nat → BitVec 64 :=
  match elim keep c with
  | some c1 => (elimSubst keep c).view fun i => w (c1.rank.getD i 0)
  | none => w

/-- **Soundness of elimination with compaction.** Who discharges `h`: the emitter, which writes
the circuit only when `elimCompact` returns it. -/
theorem elimCompact_sound {keep : List Nat} {c c2 : Circuit} {kept : Array Nat}
    (h : elimCompact keep c = some (c2, kept)) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (hs : c2.Sat pubIo w) : c.Sat pubIo (elimCompactView keep c w) := by
  unfold elimCompact at h
  cases h1 : elim keep c with
  | none => simp [h1] at h
  | some c1 =>
    cases h2 : c1.compact with
    | none => simp [h1, h2] at h
    | some c2' =>
      simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      unfold elimCompactView
      rw [h1]
      unfold Circuit.compact at h2
      by_cases hok : c1.compactOk = true
      · simp only [hok, ↓reduceIte, Option.some.injEq] at h2
        subst h2
        unfold Circuit.compactOk at hok
        simp only [Bool.and_eq_true] at hok
        exact elim_sound h1 pubIo _ (rename_sound _ _ c1 hok.1 pubIo w hs)
      · simp [hok] at h2

/-- **Completeness of elimination with compaction**: a satisfying witness of `c`, read at the
kept words, satisfies the result. -/
theorem elimCompact_complete {keep : List Nat} {c c2 : Circuit} {kept : Array Nat}
    (h : elimCompact keep c = some (c2, kept)) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (hs : c.Sat pubIo w) : c2.Sat pubIo fun k => w (kept.getD k 0) := by
  unfold elimCompact at h
  cases h1 : elim keep c with
  | none => simp [h1] at h
  | some c1 =>
    cases h2 : c1.compact with
    | none => simp [h1, h2] at h
    | some c2' =>
      simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact compact_complete c1 _ h2 pubIo w (elim_complete h1 pubIo w hs)

/-! ## Public words as forms

After elimination a public word may be pinned to a constant by its rows (`w p = c`), or read by
no row at all (a state word a step neither reads nor writes). Neither needs to be committed:
`lanes ro c` drops the rows that pin a constant public word and gives every public position a
form (`PortForm`): a word of the result, a constant, or a free value (positions naming one free
value must agree, and nothing else constrains it). The result has no public words; a prover of
lanes links the word forms, and a receiver checks the constant forms and the free values
(for a chain: start and end agree) on its own. `lanes_sound` and `lanes_complete` give the
witness maps both ways; `findRoles` proposes the roles and `portsOk` decides them. -/

inductive PortForm where
  | word (i : Nat)
  | const (c : BitVec 64)
  | free (v : Nat)
  deriving Repr, DecidableEq, Inhabited

def PortForm.eval (w f : Nat → BitVec 64) : PortForm → BitVec 64
  | .word i => w i
  | .const c => c
  | .free v => f v

/-- The word and constant a row pins: its linear part is `p ⊕ c`. -/
def pinOf (r : SlabAndRow) : Option (Nat × BitVec 64) :=
  match linPart r with
  | some ⟨c, [(p, .id)]⟩ => some (p, c)
  | _ => none

theorem pinOf_sat {r : SlabAndRow} {p : Nat} {c : BitVec 64} (h : pinOf r = some (p, c))
    (w : Nat → BitVec 64) : r.Sat w ↔ w p = c := by
  unfold pinOf at h
  split at h
  · rename_i c' p' hL
    cases h
    rw [linPart_sat hL]
    show c ^^^ w p = 0#64 ↔ w p = c
    rw [BitVec.xor_eq_zero_iff]
    exact eq_comm
  · cases h

/-- The role of each public word: `some (.const c)`, `some (.free i)`, or `none` (a word). -/
abbrev Roles := Array (Option PortForm)

def Roles.get (ro : Roles) (i : Nat) : Option PortForm := ro.getD i none

def dropped (ro : Roles) (r : SlabAndRow) : Bool :=
  match pinOf r with
  | some (p, c) => ro.get p == some (.const c)
  | none => false

def keptRows (ro : Roles) (c : Circuit) : List SlabAndRow :=
  c.base.andRows.filter fun r => !dropped ro r

/-- The circuit without public words and without the rows that pin constant public words. -/
def lanesBody (ro : Roles) (c : Circuit) : Circuit :=
  { base := { c.base with pubIoWords := [], andRows := keptRows ro c }, calls := c.calls }

def roleOk (ro : Roles) (c : Circuit) (i : Nat) : Bool :=
  match ro.get i with
  | some (.const k) => c.base.andRows.any fun r => pinOf r == some (i, k)
  | some (.word _) => false
  | some (.free v) => v == i
  | none => (lanesBody ro c).readWords.contains i

def portsOk (ro : Roles) (c : Circuit) : Bool :=
  c.base.blocks.isEmpty && c.calls.isEmpty && c.base.shoutReads.isEmpty &&
  c.base.shoutTables.isEmpty &&
  (keptRows ro c).all (fun r => (rowWords r).all fun i => (ro.get i).isNone) &&
  c.base.mulRows.all (fun r => (mulWords r).all fun i => (ro.get i).isNone) &&
  c.base.pubIoWords.all (roleOk ro c)

/-- Each public position's form, words numbered as in the compacted result. -/
def portForm (ro : Roles) (rank : Array Nat) (i : Nat) : PortForm :=
  match ro.get i with
  | some f => f
  | none => .word (rank.getD i 0)

/-- The lane circuit, the form of each public position, and the word of `c` each word is. -/
def lanes (ro : Roles) (c : Circuit) : Option (Circuit × List PortForm × Array Nat) :=
  if portsOk ro c then
    let b := lanesBody ro c
    (b.compact).map fun c3 => (c3, c.base.pubIoWords.map (portForm ro b.rank), b.keep)
  else none

structure PortsFacts (ro : Roles) (c : Circuit) : Prop where
  blocks : c.base.blocks = []
  calls : c.calls = []
  reads : c.base.shoutReads = []
  tables : c.base.shoutTables = []
  kept : ∀ r ∈ keptRows ro c, ∀ i ∈ rowWords r, ro.get i = none
  muls : ∀ r ∈ c.base.mulRows, ∀ i ∈ mulWords r, ro.get i = none
  pub : ∀ i ∈ c.base.pubIoWords, roleOk ro c i = true

theorem portsOk_facts {ro : Roles} {c : Circuit} (h : portsOk ro c = true) : PortsFacts ro c := by
  unfold portsOk at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨hb, hc⟩, hr⟩, ht⟩, hk⟩, hm⟩, hp⟩ := h
  exact ⟨hb, hc, hr, ht, hk, hm, hp⟩

/-- The witness of `c` that a lane witness `w` and free values `f` give. -/
def lanesView (ro : Roles) (rank : Array Nat) (w f : Nat → BitVec 64) (i : Nat) : BitVec 64 :=
  match ro.get i with
  | some (.const k) => k
  | some (.free _) => f i
  | _ => w (rank.getD i 0)

theorem eval_portForm {ro : Roles} {c : Circuit} (F : PortsFacts ro c) (rank : Array Nat)
    (w f : Nat → BitVec 64) {i : Nat} (hi : i ∈ c.base.pubIoWords) :
    (portForm ro rank i).eval w f = lanesView ro rank w f i := by
  have h := F.pub i hi
  unfold roleOk at h
  unfold portForm lanesView
  cases hg : ro.get i with
  | none => rfl
  | some fm =>
    rw [hg] at h
    cases fm with
    | word j => simp at h
    | const k => rfl
    | free v =>
      simp only [beq_iff_eq] at h
      subst h
      rfl

/-- **Soundness of the lane form.** Who discharges `h`: the emitter. -/
theorem lanes_sound {ro : Roles} {c c3 : Circuit} {forms : List PortForm} {kept : Array Nat}
    (h : lanes ro c = some (c3, forms, kept)) (w f : Nat → BitVec 64)
    (hs : c3.Sat [] w) (pubIo : List (BitVec 64)) (hp : pubIo = forms.map (·.eval w f)) :
    c.Sat pubIo (lanesView ro (lanesBody ro c).rank w f) := by
  unfold lanes at h
  by_cases hok : portsOk ro c = true
  · simp only [hok, ↓reduceIte] at h
    have F := portsOk_facts hok
    cases hc : (lanesBody ro c).compact with
    | none => simp [hc] at h
    | some c3' =>
      simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      unfold Circuit.compact at hc
      by_cases hco : (lanesBody ro c).compactOk = true
      · simp only [hco, ↓reduceIte, Option.some.injEq] at hc
        subst hc
        unfold Circuit.compactOk at hco
        simp only [Bool.and_eq_true] at hco
        have hb := rename_sound _ _ _ hco.1 [] w hs
        obtain ⟨⟨-, -, hand, hmul, -⟩, -⟩ := hb
        have hagree : ∀ i, ro.get i = none →
            lanesView ro (lanesBody ro c).rank w f i = w ((lanesBody ro c).rank.getD i 0) := by
          intro i hi
          simp [lanesView, hi]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · simp [hp]
        · intro k hk hkw
          simp only [hp, List.getElem_map]
          rw [eval_portForm F (lanesBody ro c).rank w f (List.getElem_mem _)]
        · intro r hr
          have hr' : r ∈ c.base.andRows := by simpa [SlabCircuit.allAndRows, F.blocks] using hr
          by_cases hd : dropped ro r = true
          · unfold dropped at hd
            split at hd
            · rename_i p k hpin
              simp only [beq_iff_eq] at hd
              rw [pinOf_sat hpin]
              simp [lanesView, hd]
            · cases hd
          · have hk : r ∈ keptRows ro c := List.mem_filter.2 ⟨hr', by simpa using hd⟩
            have hs' := hand r (by
              simp only [lanesBody, SlabCircuit.allAndRows, F.blocks, List.flatMap_nil,
                List.nil_append]
              exact hk)
            exact (row_sat_congr fun i hi => (hagree i (F.kept r hk i hi)).symm).1 hs'
        · intro r hr
          exact (mul_sat_congr fun i hi => (hagree i (F.muls r hr i hi)).symm).1 (hmul r hr)
        · intro rd hrd
          simp [SlabCircuit.allShoutReads, F.blocks, F.reads] at hrd
        · intro b hb
          simp [F.calls] at hb
      · simp [hco] at hc
  · simp [hok] at h

/-- **Completeness of the lane form**: a satisfying witness of `c`, read at the kept words, with
free values read from it, satisfies the lane circuit and the forms. -/
theorem lanes_complete {ro : Roles} {c c3 : Circuit} {forms : List PortForm} {kept : Array Nat}
    (h : lanes ro c = some (c3, forms, kept)) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (hs : c.Sat pubIo w) :
    c3.Sat [] (fun k => w (kept.getD k 0)) ∧
      pubIo = forms.map (·.eval (fun k => w (kept.getD k 0)) w) := by
  unfold lanes at h
  by_cases hok : portsOk ro c = true
  · simp only [hok, ↓reduceIte] at h
    have F := portsOk_facts hok
    cases hc : (lanesBody ro c).compact with
    | none => simp [hc] at h
    | some c3' =>
      simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨⟨hlen, hpub, hand, hmul, hreads⟩, hcalls⟩ := hs
      have hbody : (lanesBody ro c).Sat [] w := by
        refine ⟨⟨rfl, fun k hk => absurd hk (by simp), ?_, hmul, ?_⟩, hcalls⟩
        · intro r hr
          have hr' : r ∈ keptRows ro c := by
            simpa [lanesBody, SlabCircuit.allAndRows, F.blocks] using hr
          exact hand r (by
            simpa [SlabCircuit.allAndRows, F.blocks] using (List.mem_filter.1 hr').1)
        · intro rd hrd
          simp [lanesBody, SlabCircuit.allShoutReads, F.blocks, F.reads] at hrd
      refine ⟨compact_complete _ _ hc [] w hbody, ?_⟩
      have hco : (lanesBody ro c).compactOk = true := by
        unfold Circuit.compact at hc
        by_cases h' : (lanesBody ro c).compactOk = true
        · exact h'
        · simp [h'] at hc
      unfold Circuit.compactOk at hco
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hco
      apply List.ext_getElem
      · simp [hlen]
      · intro k h1 h2
        have hkw : k < c.base.pubIoWords.length := by simpa using h2
        rw [← hpub k h1 hkw]
        simp only [List.getElem_map]
        have hi : c.base.pubIoWords[k] ∈ c.base.pubIoWords := List.getElem_mem _
        generalize c.base.pubIoWords[k] = i at hi ⊢
        have hr := F.pub i hi
        unfold roleOk at hr
        unfold portForm
        cases hg : ro.get i with
        | none =>
          rw [hg] at hr
          simp only [PortForm.eval]
          rw [hco.2 i (by simpa using hr)]
        | some fm =>
          rw [hg] at hr
          cases fm with
          | word j => simp at hr
          | free v =>
            simp only [beq_iff_eq] at hr
            subst hr
            rfl
          | const k0 =>
            obtain ⟨r, hrm, hpin⟩ := List.any_eq_true.1 hr
            have := (pinOf_sat (by simpa using hpin) w).1
              (hand r (by simpa [SlabCircuit.allAndRows, F.blocks] using hrm))
            exact this
  · simp [hok] at h

/-- Roles proposed from the rows: a public word every reader of which pins it to one constant
is that constant; a public word no row and no multiplication reads is free. Untrusted:
`portsOk` decides. -/
def findRoles (c : Circuit) : Roles := Id.run do
  let n := c.base.numWords
  let mulRead := marks n (c.base.mulRows.flatMap mulWords)
  let mut st : Array (Option (Option (BitVec 64))) := Array.replicate n none
  for r in c.base.andRows do
    match pinOf r with
    | some (p, k) =>
      st := st.set! p (match st.getD p none with
        | none => some (some k)
        | some (some k') => if k' == k then some (some k) else some none
        | some none => some none)
    | none =>
      for i in rowWords r do
        st := st.set! i (some none)
  let mut ro : Roles := Array.replicate n none
  for p in c.base.pubIoWords do
    if !mulRead.getD p false then
      match st.getD p none with
      | none => ro := ro.set! p (some (.free p))
      | some (some k) => ro := ro.set! p (some (.const k))
      | some none => pure ()
  return ro

end Dsig.Compiler.SlabLinElim
