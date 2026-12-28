-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabSupercompile

/-!
# Equality of public statements from kernel bounty tables

The checker in `PanZk.Zkvm.KernelBountyLeg` compares old and new circuits and
a set of tables. `Tables.Ok` describes the decoded obligations used here.
It includes the back references from each deleted definition to its unique
row or product. The byte reads, execution order, cost and payment are separate.

`Tables.Ok.same` transports witnesses in both directions. Going forward,
recompute the two words kept by a factor. Going back, recover the four
private words of each factor and fill deleted definitions in decreasing
rank. The examples include deletion, factoring, and a comparison showing
why equivalence needs the full check on deleted definitions.
-/

namespace Dsig.Compiler.SlabSupercompileTables

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabCall Dsig.Compiler.SlabSupercompile
open Dsig.Compiler.WRegion.Slab (bit sumRow sumRow_sat)

set_option autoImplicit false

/-! ## The tables -/

/-- One word of the old kernel (`word_info`, four words a word in the book: `live, place, rank, factor`).
`place` is its name in the new kernel when it is live; `rank > 0` marks a word deleted with its definition, and
words a deleted definition reads have a greater rank or are live; `factor = g + 1` marks a word private to factor
`g`. -/
structure WordInfo where
  live : Bool
  place : Nat
  rank : Nat
  factor : Nat
  deriving DecidableEq, Repr, Inhabited

/-- What became of an old row (`old_row_tag`, `(tag, a0, a1)`): tag `0` kept as new row `a0`, tag `1` deleted as
the definition of word `a0` of kind `a1`, tag `2` the sum row of factor `a0`. -/
inductive RowTag where
  | kept (j : Nat)
  | dead (x : Nat) (kind : Kind)
  | factorSum (f : Nat)
  deriving DecidableEq, Repr

/-- What became of an old product (`old_mul_tag`): kept as new product `j`, deleted as the definition of its two
halves `lo, hi`, or the first or second product of a factor. -/
inductive MulTag where
  | kept (j : Nat)
  | deadMul (lo hi : Nat)
  | factorM (f : Nat)
  | factorN (f : Nat)
  deriving DecidableEq, Repr

/-- Where a new row or product came from (`new_row_back`, `new_mul_back`): a kept old one, or a factor. -/
inductive Back where
  | kept (j : Nat)
  | factor (f : Nat)
  deriving DecidableEq, Repr

/-- The deleted definition of a deleted word (`dead_def`): an old row or an old product. -/
inductive DeadDef where
  | row (j : Nat)
  | mul (j : Nat)
  deriving DecidableEq, Repr

/-- One `Factor` (sixteen words in the book, `factors[16 g ..]`): old products `m = f * a`, `n = f * b` and old row
`sum`, `x = lo₁ + lo₂`, become new row `nr`, `place lo₁ = place a + place b`, and new product `nm`,
`place f * place lo₁ = (place x, place hi₁)`. The `swap` bits say which way round the operands are written. -/
structure Factor where
  m : Nat
  n : Nat
  sum : Nat
  nr : Nat
  nm : Nat
  f : Nat
  a : Nat
  b : Nat
  lo₁ : Nat
  hi₁ : Nat
  lo₂ : Nat
  hi₂ : Nat
  x : Nat
  swapM : Bool
  swapN : Bool
  swapS : Bool
  deriving DecidableEq, Repr, Inhabited

structure Tables where
  info : List WordInfo
  rowTag : List RowTag
  mulTag : List MulTag
  rowBack : List Back
  mulBack : List Back
  deadDef : List DeadDef
  factors : List Factor
  deriving Repr

def Tables.word (t : Tables) (u : Nat) : WordInfo := t.info.getD u default
def Tables.factor (t : Tables) (g : Nat) : Factor := t.factors.getD g default
/-- The new name of an old word. -/
def Tables.place (t : Tables) (u : Nat) : Nat := (t.word u).place

/-! ## What the book asks -/

/-- `P` of an entry that is there. -/
def Has {α : Type} (P : α → Prop) : Option α → Prop
  | some a => P a
  | none => False

instance Has.dec {α : Type} (P : α → Prop) [∀ a, Decidable (P a)] : ∀ o, Decidable (Has P o)
  | some a => inferInstanceAs (Decidable (P a))
  | none => inferInstanceAs (Decidable False)

theorem Has.of {α : Type} {P : α → Prop} {o : Option α} {a : α} (h : Has P o) (e : o = some a) : P a := by
  subst e; exact h

/-- The product of two words, in bare words. -/
def bare (a b lo hi : Nat) : SlabMul64Row := ⟨.word a, .word b, .word lo, .word hi⟩

/-- `readBareMul`: four forms of one bare word each; the halves are two words,
neither an operand. -/
def BareMul (m : SlabMul64Row) (a b lo hi : Nat) : Prop :=
  m = bare a b lo hi ∧ lo ≠ hi ∧ lo ≠ a ∧ lo ≠ b ∧ hi ≠ a ∧ hi ≠ b

instance (m : SlabMul64Row) (a b lo hi : Nat) : Decidable (BareMul m a b lo hi) := by
  unfold BareMul
  infer_instance

/-- The word of the first term of a form: the operand of a bare form. -/
def word0 (l : SlabLin) : Nat := (l.terms.headD (0, .id)).1

/-- What `checkSumRow` means of the row it reads: it says `z = u + v`. The book
accepts the forms of `sumRow u v (u ≪ 1) (v ≪ 1) false z` with their terms in any order and `≪ 1` written either
way `bounty_hunter` writes it. -/
def IsSum (r : SlabAndRow) (u v z : Nat) : Prop := ∀ w : Nat → BitVec 64, r.Sat w ↔ w z = w u + w v

/-- Term walk mode 3: each word is live and of no factor. -/
def Plain (t : Tables) (ws : List Nat) : Prop := ∀ i ∈ ws, (t.word i).live = true ∧ (t.word i).factor = 0

def RowTag.defines (u : Nat) : RowTag → Bool
  | .dead x _ => x == u
  | _ => false

def MulTag.defines (u : Nat) : MulTag → Bool
  | .deadMul lo hi => u == lo || u == hi
  | _ => false

/-- Region 5 mode 1: old row `j`, `r`, under its tag. With
`mend`, a deleted row is the entry of `dead_def` for its word. -/
def RowTag.Ok (mend : Bool) (c d : Circuit) (t : Tables) (j : Nat) (r : SlabAndRow) : RowTag → Prop
  -- Kept as new row `i`, which links back, and is `r` renamed, term for term.
  | .kept i => i < d.base.andRows.length ∧ t.rowBack[i]? = some (.kept j) ∧
      d.base.andRows[i]? = some (renRow t.place r) ∧ Plain t (rowWords r)
  -- Deleted definitions use the rank order from term walk mode 2.
  | .dead x kind => x < c.base.numWords ∧ 0 < (t.word x).rank ∧
      (mend = true → t.deadDef[x]? = some (.row j)) ∧ kind.defines x r = true ∧
      ∀ i ∈ rowWords r, i ≠ x → (t.word i).live = true ∨ (t.word x).rank < (t.word i).rank
  | .factorSum f => f < t.factors.length ∧ (t.factor f).sum = j

instance RowTag.decOk (mend : Bool) (c d : Circuit) (t : Tables) (j : Nat) (r : SlabAndRow) :
    ∀ tg, Decidable (RowTag.Ok mend c d t j r tg)
  | .kept _ => by dsimp only [RowTag.Ok, Plain]; infer_instance
  | .dead _ _ => by dsimp only [RowTag.Ok, Plain]; infer_instance
  | .factorSum _ => by dsimp only [RowTag.Ok, Plain]; infer_instance

/-- Region 5 mode 2: old product `j`, `m`, under its tag.
With `mend`, both halves of a deleted product name it in `dead_def`. -/
def MulTag.Ok (mend : Bool) (_c d : Circuit) (t : Tables) (j : Nat) (m : SlabMul64Row) : MulTag → Prop
  | .kept i => i < d.base.mulRows.length ∧ t.mulBack[i]? = some (.kept j) ∧
      d.base.mulRows[i]? = some (renMul t.place m) ∧ Plain t (mulWords m)
  -- A deleted product defines both halves.
  | .deadMul lo hi => BareMul m (word0 m.lhs) (word0 m.rhs) lo hi ∧ 0 < (t.word lo).rank ∧
      (t.word lo).rank = (t.word hi).rank ∧
      (mend = true → t.deadDef[lo]? = some (.mul j) ∧ t.deadDef[hi]? = some (.mul j)) ∧
      ((t.word (word0 m.lhs)).live = true ∨ (t.word lo).rank < (t.word (word0 m.lhs)).rank) ∧
      ((t.word (word0 m.rhs)).live = true ∨ (t.word lo).rank < (t.word (word0 m.rhs)).rank)
  | .factorM f => f < t.factors.length ∧ (t.factor f).m = j
  | .factorN f => f < t.factors.length ∧ (t.factor f).n = j

instance MulTag.decOk (mend : Bool) (c d : Circuit) (t : Tables) (j : Nat) (m : SlabMul64Row) :
    ∀ tg, Decidable (MulTag.Ok mend c d t j m tg)
  | .kept _ => by dsimp only [MulTag.Ok, Plain, BareMul]; infer_instance
  | .deadMul _ _ => by dsimp only [MulTag.Ok, Plain, BareMul]; infer_instance
  | .factorM _ => by dsimp only [MulTag.Ok, Plain, BareMul]; infer_instance
  | .factorN _ => by dsimp only [MulTag.Ok, Plain, BareMul]; infer_instance

/-- Region 5 mode 3: new row `i` links to an old row kept as it, or to a factor
whose new row it is. -/
def Back.RowOk (c : Circuit) (t : Tables) (i : Nat) : Back → Prop
  | .kept j => j < c.base.andRows.length ∧ t.rowTag[j]? = some (.kept i)
  | .factor f => f < t.factors.length ∧ (t.factor f).nr = i

/-- Region 5 mode 4: the same of new product `i`. -/
def Back.MulOk (c : Circuit) (t : Tables) (i : Nat) : Back → Prop
  | .kept j => j < c.base.mulRows.length ∧ t.mulTag[j]? = some (.kept i)
  | .factor f => f < t.factors.length ∧ (t.factor f).nm = i

instance Back.decRowOk (c : Circuit) (t : Tables) (i : Nat) : ∀ b, Decidable (Back.RowOk c t i b)
  | .kept _ => by dsimp only [Back.RowOk]; infer_instance
  | .factor _ => by dsimp only [Back.RowOk]; infer_instance

instance Back.decMulOk (c : Circuit) (t : Tables) (i : Nat) : ∀ b, Decidable (Back.MulOk c t i b)
  | .kept _ => by dsimp only [Back.MulOk]; infer_instance
  | .factor _ => by dsimp only [Back.MulOk]; infer_instance

/-- Region 4 mode 6, at old word `u`: a live word is named by the number of live
words before it and has no rank; a word with a rank is not live, and `dead_def` names a deleted row or product
that defines it. -/
def DeadDef.Ok (c : Circuit) (t : Tables) (u : Nat) : DeadDef → Prop
  | .row j => j < c.base.andRows.length ∧ Has (fun tg => tg.defines u = true) t.rowTag[j]?
  | .mul j => j < c.base.mulRows.length ∧ Has (fun tg => tg.defines u = true) t.mulTag[j]?

instance DeadDef.decOk (c : Circuit) (t : Tables) (u : Nat) : ∀ e, Decidable (DeadDef.Ok c t u e)
  | .row _ => by dsimp only [DeadDef.Ok]; infer_instance
  | .mul _ => by dsimp only [DeadDef.Ok]; infer_instance

def WordOk (c : Circuit) (t : Tables) (u : Nat) : Prop :=
  ((t.word u).live = true →
      (t.word u).place = ((List.range u).filter fun v => (t.word v).live).length ∧ (t.word u).rank = 0) ∧
    (0 < (t.word u).rank → (t.word u).live = false ∧ Has (DeadDef.Ok c t u) t.deadDef[u]?)

instance WordOk.dec (c : Circuit) (t : Tables) (u : Nat) : Decidable (WordOk c t u) := by
  dsimp only [WordOk]; infer_instance

/-- Region 6, factor `g`. -/
structure FactorOk (c d : Circuit) (t : Tables) (g : Nat) (φ : Factor) : Prop where
  idx : φ.m < c.base.mulRows.length ∧ φ.n < c.base.mulRows.length ∧ φ.m ≠ φ.n ∧ φ.sum < c.base.andRows.length ∧
    φ.nr < d.base.andRows.length ∧ φ.nm < d.base.mulRows.length
  tags : t.mulTag[φ.m]? = some (.factorM g) ∧ t.mulTag[φ.n]? = some (.factorN g) ∧
    t.rowTag[φ.sum]? = some (.factorSum g) ∧ t.rowBack[φ.nr]? = some (.factor g) ∧ t.mulBack[φ.nm]? = some (.factor g)
  distinct : [φ.lo₁, φ.hi₁, φ.lo₂, φ.hi₂].Nodup
  priv : ∀ u ∈ [φ.lo₁, φ.hi₁, φ.lo₂, φ.hi₂], u < c.base.numWords ∧ (t.word u).factor = g + 1 ∧ u ∉ [φ.f, φ.a, φ.b, φ.x]
  open_ : ∀ v ∈ [φ.f, φ.a, φ.b, φ.x], v < c.base.numWords ∧ (t.word v).factor = 0
  live : ∀ v ∈ [φ.f, φ.a, φ.b, φ.x, φ.lo₁, φ.hi₁], v < c.base.numWords ∧ (t.word v).live = true
  gone : ∀ v ∈ [φ.lo₂, φ.hi₂], (t.word v).live = false ∧ (t.word v).rank = 0
  oldM : Has (fun m => BareMul m (if φ.swapM then φ.a else φ.f) (if φ.swapM then φ.f else φ.a) φ.lo₁ φ.hi₁)
    c.base.mulRows[φ.m]?
  oldN : Has (fun m => BareMul m (if φ.swapN then φ.b else φ.f) (if φ.swapN then φ.f else φ.b) φ.lo₂ φ.hi₂)
    c.base.mulRows[φ.n]?
  oldSum : Has (fun r => IsSum r (if φ.swapS then φ.lo₂ else φ.lo₁) (if φ.swapS then φ.lo₁ else φ.lo₂) φ.x)
    c.base.andRows[φ.sum]?
  newSum : Has (fun r => IsSum r (t.place φ.a) (t.place φ.b) (t.place φ.lo₁)) d.base.andRows[φ.nr]?
  newMul : Has (fun m => BareMul m (t.place φ.f) (t.place φ.lo₁) (t.place φ.x) (t.place φ.hi₁)) d.base.mulRows[φ.nm]?

/-- A kernel the book reads: `SLBC` v1, no tables, no table reads (`parseSlbc`), no
calls. -/
abbrev Flat (c : Circuit) : Prop :=
  c.calls = [] ∧ c.base.blocks = [] ∧ c.base.shoutTables = [] ∧ c.base.shoutReads = []

/-- **What the book checks of the tables**, with or without the mend. -/
structure Tables.OkWith (mend : Bool) (c d : Circuit) (t : Tables) : Prop where
  flatOld : Flat c
  flatNew : Flat d
  /-- Region 4 modes 0 and 1: every word a public word, a row or a product of the
  old kernel names is one of its words. -/
  bounded : (∀ i ∈ c.base.pubIoWords, i < c.base.numWords) ∧
    (∀ r ∈ c.base.andRows, ∀ i ∈ rowWords r, i < c.base.numWords) ∧
    (∀ m ∈ c.base.mulRows, ∀ i ∈ mulWords m, i < c.base.numWords)
  /-- Region 4 mode 4: the public words, in place, renamed. -/
  pubs : d.base.pubIoWords.length = c.base.pubIoWords.length ∧
    ∀ k < c.base.pubIoWords.length, Has (fun u => (t.word u).live = true ∧ (t.word u).factor = 0 ∧
      d.base.pubIoWords[k]? = some (t.place u)) c.base.pubIoWords[k]?
  /-- Region 4 mode 6. -/
  words : ∀ u < c.base.numWords, WordOk c t u
  /-- The new kernel has the live words. -/
  count : ((List.range c.base.numWords).filter fun u => (t.word u).live).length = d.base.numWords
  /-- Region 5 mode 1. -/
  oldRows : ∀ j < c.base.andRows.length,
    Has (fun r => Has (RowTag.Ok mend c d t j r) t.rowTag[j]?) c.base.andRows[j]?
  /-- Region 5 mode 2. -/
  oldMuls : ∀ j < c.base.mulRows.length,
    Has (fun m => Has (MulTag.Ok mend c d t j m) t.mulTag[j]?) c.base.mulRows[j]?
  /-- Region 5 mode 3. -/
  newRows : ∀ i < d.base.andRows.length, Has (Back.RowOk c t i) t.rowBack[i]?
  /-- Region 5 mode 4. -/
  newMuls : ∀ i < d.base.mulRows.length, Has (Back.MulOk c t i) t.mulBack[i]?
  /-- Region 6. -/
  factors : ∀ g < t.factors.length, FactorOk c d t g (t.factor g)

/-- What the book with the mend checks of the tables. -/
abbrev Tables.Ok (c d : Circuit) (t : Tables) : Prop := Tables.OkWith true c d t

/-! ## Facts about the tables -/

section
variable {mend : Bool} {c d : Circuit} {t : Tables}

theorem count_succ (p : Nat → Bool) (k : Nat) :
    ((List.range (k + 1)).filter p).length = ((List.range k).filter p).length + (if p k then 1 else 0) := by
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : p k <;> simp [h]

theorem count_mono (p : Nat → Bool) {k l : Nat} (h : k ≤ l) :
    ((List.range k).filter p).length ≤ ((List.range l).filter p).length := by
  induction l with
  | zero => obtain rfl := Nat.le_zero.1 h; exact Nat.le_refl _
  | succ l ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · rw [count_succ]; exact Nat.le_trans (ih (Nat.le_of_lt_succ h)) (Nat.le_add_right _ _)
    · subst h; exact Nat.le_refl _

theorem Tables.OkWith.live_rank (h : t.OkWith mend c d) {u : Nat} (hu : u < c.base.numWords) (hl : (t.word u).live = true) :
    (t.word u).rank = 0 :=
  ((h.words u hu).1 hl).2

/-- Two live words have two names. -/
theorem Tables.OkWith.place_inj (h : t.OkWith mend c d) {u v : Nat} (hu : u < c.base.numWords) (hv : v < c.base.numWords)
    (lu : (t.word u).live = true) (lv : (t.word v).live = true) (e : t.place u = t.place v) : u = v := by
  have pu := ((h.words u hu).1 lu).1
  have pv := ((h.words v hv).1 lv).1
  unfold Tables.place at e
  rw [pu, pv] at e
  have step : ∀ {a b : Nat}, a < b → (t.word a).live = true →
      ((List.range a).filter fun v => (t.word v).live).length < ((List.range b).filter fun v => (t.word v).live).length :=
    fun {a b} hab la => by
      have := count_mono (fun v => (t.word v).live) (k := a + 1) (l := b) hab
      rw [count_succ, ite_eq_left la] at this
      omega
  rcases Nat.lt_trichotomy u v with l | l | l
  · exact absurd e (Nat.ne_of_lt (step l lu))
  · exact l
  · exact absurd e (Nat.ne_of_lt (step l lv)).symm

/-- A word of an old row is a word of the old kernel. -/
theorem Tables.OkWith.row_word (h : t.OkWith mend c d) {r : SlabAndRow} (hr : r ∈ c.base.andRows) {i : Nat} (hi : i ∈ rowWords r) :
    i < c.base.numWords := h.bounded.2.1 r hr i hi

theorem Tables.OkWith.mul_word (h : t.OkWith mend c d) {m : SlabMul64Row} (hm : m ∈ c.base.mulRows) {i : Nat} (hi : i ∈ mulWords m) :
    i < c.base.numWords := h.bounded.2.2 m hm i hi

/-- A factor's own words `f, a, b, x` are live words of no factor. -/
theorem Tables.OkWith.open_word (h : t.OkWith mend c d) {g : Nat} (hg : g < t.factors.length) {v : Nat}
    (hv : v ∈ [(t.factor g).f, (t.factor g).a, (t.factor g).b, (t.factor g).x]) :
    v < c.base.numWords ∧ (t.word v).live = true ∧ (t.word v).factor = 0 := by
  have F := h.factors g hg
  have l := F.live v (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    rcases hv with e | e | e | e <;> simp [e])
  exact ⟨l.1, l.2, (F.open_ v hv).2⟩

end

theorem bare_sat (a b lo hi : Nat) (w : Nat → BitVec 64) :
    (bare a b lo hi).Sat w ↔ (w a).toNat * (w b).toNat = (w lo).toNat + 2 ^ 64 * (w hi).toNat := by
  simp only [bare, SlabMul64Row.Sat, eval_word]

theorem swap_sat (s : Bool) (f a lo hi : Nat) (w : Nat → BitVec 64) :
    (bare (if s then a else f) (if s then f else a) lo hi).Sat w ↔
      (w f).toNat * (w a).toNat = (w lo).toNat + 2 ^ 64 * (w hi).toNat := by
  cases s
  · exact bare_sat ..
  · rw [ite_eq_left rfl, ite_eq_left rfl, bare_sat, Nat.mul_comm (w a).toNat (w f).toNat]

theorem mulWords_bare (a b lo hi : Nat) : mulWords (bare a b lo hi) = [a, b, lo, hi] := rfl

theorem word0_word (i : Nat) : word0 (SlabLin.word i) = i := rfl

/-- The halves of a product, when a row says what they are. -/
theorem halves_of {F A lo hi : BitVec 64} (h : F.toNat * A.toNat = lo.toNat + 2 ^ 64 * hi.toNat) :
    lo = BitVec.ofNat 64 (F.toNat * A.toNat) ∧ hi = BitVec.ofNat 64 (F.toNat * A.toNat / 2 ^ 64) :=
  halves (h.symm.trans (mul_halves F A))

/-- `lo (f * a) + lo (f * b) = lo (f * (a + b))`, modulo `2 ^ 64`. -/
theorem low_add (F A B : BitVec 64) :
    BitVec.ofNat 64 (F.toNat * A.toNat) + BitVec.ofNat 64 (F.toNat * B.toNat) = BitVec.ofNat 64 (F.toNat * (A + B).toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_add, Nat.mul_mod_mod,
    Nat.mul_add]
  exact (Nat.add_mod _ _ _).symm

theorem isSum_swap {r : SlabAndRow} {s : Bool} {u v z : Nat} (h : IsSum r (if s then v else u) (if s then u else v) z)
    (w : Nat → BitVec 64) : r.Sat w ↔ w z = w u + w v := by
  cases s
  · exact h w
  · rw [h w, ite_eq_left rfl, ite_eq_left rfl, BitVec.add_comm]

/-! ## From the old kernel to the new -/

/-- What old word `u` is worth in the new kernel: its own value, but for the two words a factor keeps, `a + b` and
the high half of `f * (a + b)`. -/
def newVal (t : Tables) (w : Nat → BitVec 64) (u : Nat) : BitVec 64 :=
  match (t.word u).factor with
  | 0 => w u
  | g + 1 =>
    if u = (t.factor g).lo₁ then w (t.factor g).a + w (t.factor g).b
    else if u = (t.factor g).hi₁ then
      BitVec.ofNat 64 ((w (t.factor g).f).toNat * (w (t.factor g).a + w (t.factor g).b).toNat / 2 ^ 64)
    else w u

/-- The witness of the new kernel: new word `v` is the live old word named `v`. -/
noncomputable def newWit (t : Tables) (n : Nat) (w : Nat → BitVec 64) (v : Nat) : BitVec 64 :=
  newVal t w (Classical.epsilon fun u => u < n ∧ (t.word u).live = true ∧ t.place u = v)

theorem newVal_open {t : Tables} {w : Nat → BitVec 64} {u : Nat} (h : (t.word u).factor = 0) : newVal t w u = w u := by
  simp only [newVal, h]

section
variable {c d : Circuit} {t : Tables} {mend : Bool}

theorem newWit_place (h : t.OkWith mend c d) (w : Nat → BitVec 64) {u : Nat} (hu : u < c.base.numWords)
    (lu : (t.word u).live = true) : newWit t c.base.numWords w (t.place u) = newVal t w u := by
  have ex : ∃ u', u' < c.base.numWords ∧ (t.word u').live = true ∧ t.place u' = t.place u := ⟨u, hu, lu, rfl⟩
  obtain ⟨h1, h2, h3⟩ := Classical.epsilon_spec ex
  unfold newWit
  rw [h.place_inj h1 hu h2 lu h3]

theorem old_new (h : t.OkWith mend c d) {pub : List (BitVec 64)} {w : Nat → BitVec 64} (hw : c.Sat pub w) :
    d.Sat pub (newWit t c.base.numWords w) := by
  obtain ⟨⟨hlen, hpub, hrows, hmuls, -⟩, -⟩ := hw
  obtain ⟨-, cb, -, -⟩ := h.flatOld
  obtain ⟨dcalls, db, -, dreads⟩ := h.flatNew
  have rowc : ∀ {r}, r ∈ c.base.andRows → r.Sat w := fun hr => hrows _ (by simpa [SlabCircuit.allAndRows, cb] using hr)
  -- an old word that is live and of no factor keeps its value
  have keep : ∀ u, u < c.base.numWords → (t.word u).live = true → (t.word u).factor = 0 →
      newWit t c.base.numWords w (t.place u) = w u := fun u hu lu fu => by
    rw [newWit_place h w hu lu, newVal_open fu]
  -- a factor's words in the new kernel
  have fac : ∀ g, g < t.factors.length →
      newWit t c.base.numWords w (t.place (t.factor g).lo₁) = w (t.factor g).a + w (t.factor g).b ∧
      newWit t c.base.numWords w (t.place (t.factor g).hi₁) =
        BitVec.ofNat 64 ((w (t.factor g).f).toNat * (w (t.factor g).a + w (t.factor g).b).toNat / 2 ^ 64) ∧
      w (t.factor g).x = BitVec.ofNat 64 ((w (t.factor g).f).toNat * (w (t.factor g).a + w (t.factor g).b).toNat) := by
    intro g hg
    obtain ⟨⟨hm, hn, -, hs, -, -⟩, -, nd, priv, -, live, -, oldM, oldN, oldSum, -, -⟩ := h.factors g hg
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true] at nd
    obtain ⟨⟨d1, d2, d3⟩, ⟨d4, d5⟩, d6⟩ := nd
    have pl1 := priv (t.factor g).lo₁ (by simp)
    have ph1 := priv (t.factor g).hi₁ (by simp)
    have ll1 := live (t.factor g).lo₁ (by simp)
    have lh1 := live (t.factor g).hi₁ (by simp)
    refine ⟨?_, ?_, ?_⟩
    · rw [newWit_place h w ll1.1 ll1.2]
      simp [newVal, pl1.2.1]
    · rw [newWit_place h w lh1.1 lh1.2]
      simp [newVal, ph1.2.1, Ne.symm d1]
    · obtain ⟨m, em⟩ : ∃ m, c.base.mulRows[(t.factor g).m]? = some m := ⟨_, List.getElem?_eq_getElem hm⟩
      obtain ⟨n, en⟩ : ∃ n, c.base.mulRows[(t.factor g).n]? = some n := ⟨_, List.getElem?_eq_getElem hn⟩
      obtain ⟨s, es⟩ : ∃ s, c.base.andRows[(t.factor g).sum]? = some s := ⟨_, List.getElem?_eq_getElem hs⟩
      have sm := hmuls m (List.mem_of_getElem? em)
      have sn := hmuls n (List.mem_of_getElem? en)
      rw [(oldM.of em).1, swap_sat] at sm
      rw [(oldN.of en).1, swap_sat] at sn
      rw [(isSum_swap (oldSum.of es) w).1 (rowc (List.mem_of_getElem? es)), (halves_of sm).1, (halves_of sn).1, low_add]
  refine ⟨⟨by rw [hlen, h.pubs.1], fun k hk hkw => ?_, fun r hr => ?_, fun m hm => ?_, fun rd hrd => ?_⟩, fun b hb => ?_⟩
  · -- the public words
    have hkc : k < c.base.pubIoWords.length := by rw [← h.pubs.1]; exact hkw
    obtain ⟨lu, fu, e⟩ := (h.pubs.2 k hkc).of (List.getElem?_eq_getElem hkc)
    have e' : d.base.pubIoWords[k] = t.place c.base.pubIoWords[k] :=
      Option.some.inj ((List.getElem?_eq_getElem hkw).symm.trans e)
    rw [e', keep _ (h.bounded.1 _ (List.getElem_mem (h := hkc))) lu fu]
    exact hpub k hk hkc
  · -- the rows
    have hr' : r ∈ d.base.andRows := by simpa [SlabCircuit.allAndRows, db] using hr
    obtain ⟨i, ei⟩ := List.mem_iff_getElem?.1 hr'
    obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 ei
    have B := h.newRows i hi
    cases eb : t.rowBack[i]? with
    | none => rw [eb] at B; exact (B : False).elim
    | some b =>
    cases b with
    | kept j =>
      obtain ⟨hj, ht⟩ := B.of eb
      obtain ⟨r0, er0⟩ : ∃ r0, c.base.andRows[j]? = some r0 := ⟨_, List.getElem?_eq_getElem hj⟩
      obtain ⟨-, -, ed, pl⟩ := ((h.oldRows _ (List.getElem?_eq_some_iff.mp er0).1).of er0).of ht
      rw [ei, Option.some.injEq] at ed
      rw [ed, renRow_sat]
      refine (row_sat_congr fun u hu => ?_).2 (rowc (List.mem_of_getElem? er0))
      exact keep u (h.row_word (List.mem_of_getElem? er0) hu) (pl u hu).1 (pl u hu).2
    | factor g =>
      obtain ⟨hg, e⟩ := B.of eb
      have ei' : d.base.andRows[(t.factor g).nr]? = some r := by rw [e]; exact ei
      have ns := (h.factors g hg).newSum.of ei'
      obtain ⟨f1, -, -⟩ := fac g hg
      have oa := h.open_word hg (v := (t.factor g).a) (by simp)
      have ob := h.open_word hg (v := (t.factor g).b) (by simp)
      rw [ns (newWit t c.base.numWords w), f1, keep _ oa.1 oa.2.1 oa.2.2, keep _ ob.1 ob.2.1 ob.2.2]
  · -- the products
    obtain ⟨i, ei⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 ei
    have B := h.newMuls i hi
    cases eb : t.mulBack[i]? with
    | none => rw [eb] at B; exact (B : False).elim
    | some b =>
    cases b with
    | kept j =>
      obtain ⟨hj, ht⟩ := B.of eb
      obtain ⟨m0, em0⟩ : ∃ m0, c.base.mulRows[j]? = some m0 := ⟨_, List.getElem?_eq_getElem hj⟩
      obtain ⟨-, -, ed, pl⟩ := ((h.oldMuls _ (List.getElem?_eq_some_iff.mp em0).1).of em0).of ht
      rw [ei, Option.some.injEq] at ed
      rw [ed, renMul_sat]
      refine (mul_sat_congr fun u hu => ?_).2 (hmuls m0 (List.mem_of_getElem? em0))
      exact keep u (h.mul_word (List.mem_of_getElem? em0) hu) (pl u hu).1 (pl u hu).2
    | factor g =>
      obtain ⟨hg, e⟩ := B.of eb
      have ei' : d.base.mulRows[(t.factor g).nm]? = some m := by rw [e]; exact ei
      have nm := (h.factors g hg).newMul.of ei'
      obtain ⟨f1, f2, f3⟩ := fac g hg
      have opf := h.open_word hg (v := (t.factor g).f) (by simp)
      have opx := h.open_word hg (v := (t.factor g).x) (by simp)
      rw [nm.1, bare_sat, f1, f2, keep _ opf.1 opf.2.1 opf.2.2, keep _ opx.1 opx.2.1 opx.2.2, f3]
      exact mul_halves _ _
  · simp [SlabCircuit.allShoutReads, db, dreads] at hrd
  · simp [dcalls] at hb

end

/-! ## From the new kernel to the old -/

/-- An old word that is live and of no factor, read in the new kernel; `0` for any other. -/
def keptVal (t : Tables) (w' : Nat → BitVec 64) (u : Nat) : BitVec 64 :=
  if (t.word u).live = true ∧ (t.word u).factor = 0 then w' (t.place u) else 0

/-- What old word `u` is worth before the deleted words are filled in: a kept word as the new kernel has it, a
factor's four private words the halves of `f * a` and `f * b`. -/
def oldVal (t : Tables) (w' : Nat → BitVec 64) (u : Nat) : BitVec 64 :=
  match (t.word u).factor with
  | 0 => keptVal t w' u
  | g + 1 =>
    let F := (keptVal t w' (t.factor g).f).toNat
    let A := (keptVal t w' (t.factor g).a).toNat
    let B := (keptVal t w' (t.factor g).b).toNat
    if u = (t.factor g).lo₁ then BitVec.ofNat 64 (F * A)
    else if u = (t.factor g).hi₁ then BitVec.ofNat 64 (F * A / 2 ^ 64)
    else if u = (t.factor g).lo₂ then BitVec.ofNat 64 (F * B)
    else if u = (t.factor g).hi₂ then BitVec.ofNat 64 (F * B / 2 ^ 64)
    else 0

/-- The value the one deleted definition of word `i` gives it, from the other words of `w`. -/
noncomputable def deadVal (c : Circuit) (t : Tables) (w : Nat → BitVec 64) (i : Nat) : BitVec 64 :=
  match t.deadDef[i]? with
  | some (.row j) =>
    match c.base.andRows[j]? with
    | some r => Classical.epsilon fun v => r.Sat (upd w i v)
    | none => 0
  | some (.mul j) =>
    match c.base.mulRows[j]?, t.mulTag[j]? with
    | some m, some (.deadMul lo _) => if i = lo then mulLo m w else mulHi m w
    | _, _ => 0
  | none => 0

section
variable {c d : Circuit} {t : Tables}

/-- **Deleted words, filled in by rank.** From any `w0`, the deleted words of rank at most `k` can be set so that
every deleted definition of rank at most `k` holds, and no other word moves. -/
theorem fill (h : t.OkWith true c d) : ∀ (k : Nat) (w0 : Nat → BitVec 64), ∃ w : Nat → BitVec 64,
    (∀ i, ¬(i < c.base.numWords ∧ 0 < (t.word i).rank ∧ (t.word i).rank ≤ k) → w i = w0 i) ∧
    (∀ (j : Nat) (r : SlabAndRow) (x : Nat) (kind : Kind), c.base.andRows[j]? = some r → t.rowTag[j]? = some (.dead x kind) → (t.word x).rank ≤ k → r.Sat w) ∧
    (∀ (j : Nat) (m : SlabMul64Row) (lo hi : Nat), c.base.mulRows[j]? = some m → t.mulTag[j]? = some (.deadMul lo hi) → (t.word lo).rank ≤ k → m.Sat w)
  | 0, w0 => by
    refine ⟨w0, fun _ _ => rfl, fun j r x kind er et hk => ?_, fun j m lo hi em et hk => ?_⟩
    · obtain ⟨-, hx, -⟩ := ((h.oldRows _ (List.getElem?_eq_some_iff.mp er).1).of er).of et
      omega
    · obtain ⟨-, hx, -⟩ := ((h.oldMuls _ (List.getElem?_eq_some_iff.mp em).1).of em).of et
      omega
  | k + 1, w0 => by
    let w1 : Nat → BitVec 64 := fun i =>
      if i < c.base.numWords ∧ (t.word i).rank = k + 1 then deadVal c t w0 i else w0 i
    obtain ⟨w, hA, hB, hC⟩ := fill h k w1
    -- a word that is not deleted at rank `k + 1` is the same in `w0` and `w1`
    have same1 : ∀ i, ¬(i < c.base.numWords ∧ (t.word i).rank = k + 1) → w1 i = w0 i := fun i hi => by
      simp only [w1, hi, ↓reduceIte]
    -- a live word, or one of a greater rank, moves in neither step
    have still : ∀ i, i < c.base.numWords → ((t.word i).live = true ∨ k + 1 < (t.word i).rank) →
        w i = w0 i ∧ w1 i = w0 i := by
      intro i hi hl
      have r0 : (t.word i).rank = 0 ∨ k + 1 < (t.word i).rank := hl.imp_left fun l => h.live_rank hi l
      exact ⟨(hA i fun ⟨_, a, b⟩ => by omega).trans (same1 i fun ⟨_, a⟩ => by omega), same1 i fun ⟨_, a⟩ => by omega⟩
    refine ⟨w, fun i hi => (hA i fun ⟨a, b, e⟩ => hi ⟨a, b, by omega⟩).trans
      (same1 i fun ⟨a, e⟩ => hi ⟨a, by omega, by omega⟩), fun j r x kind er et hk => ?_, fun j m lo hi em et hk => ?_⟩
    · rcases Nat.lt_or_eq_of_le hk with hk | hk
      · exact hB j r x kind er et (by omega)
      obtain ⟨hxn, hx0, hmend, hdef, hrd⟩ := ((h.oldRows _ (List.getElem?_eq_some_iff.mp er).1).of er).of et
      have hdd := hmend rfl
      have hrm := List.mem_of_getElem? er
      -- the row holds of `w1`, where its word has the value its definition gives
      have s1 : r.Sat w1 := by
        have spec := Classical.epsilon_spec (Kind.exists_ hdef w0)
        refine (row_sat_congr fun i hi => ?_).1 spec
        by_cases ix : i = x
        · subst ix
          simp [w1, hxn, hk, deadVal, hdd, er, upd]
        · rw [upd_other w0 x _ i (by simpa using ix)]
          exact ((still i (h.row_word hrm hi) ((hrd i hi ix).imp_right fun l => hk ▸ l)).2).symm
      refine (row_sat_congr fun i hi => ?_).2 s1
      by_cases ix : i = x
      · subst ix; exact hA i fun ⟨_, _, b⟩ => by omega
      · have := still i (h.row_word hrm hi) ((hrd i hi ix).imp_right fun l => hk ▸ l)
        rw [this.1, this.2]
    · rcases Nat.lt_or_eq_of_le hk with hk | hk
      · exact hC j m lo hi em et (by omega)
      obtain ⟨⟨bm, d1, d2, d3, d4, d5⟩, hl0, hlh, hmend, ha, hb⟩ := ((h.oldMuls _ (List.getElem?_eq_some_iff.mp em).1).of em).of et
      obtain ⟨ddl, ddh⟩ := hmend rfl
      have hmm := List.mem_of_getElem? em
      generalize word0 m.lhs = a at bm d2 d4 ha
      generalize word0 m.rhs = b at bm d3 d5 hb
      subst bm
      have wd : ∀ i ∈ [a, b, lo, hi], i < c.base.numWords := fun i hi' => h.mul_word hmm (by rw [mulWords_bare]; exact hi')
      have sa := still a (wd a (by simp)) (ha.imp_right fun l => hk ▸ l)
      have sb := still b (wd b (by simp)) (hb.imp_right fun l => hk ▸ l)
      have hlo : w lo = mulLo (bare a b lo hi) w0 := by
        rw [hA lo fun ⟨_, _, e⟩ => by omega]
        simp [w1, wd lo (by simp), hk, deadVal, ddl, em, et]
      have hhi : w hi = mulHi (bare a b lo hi) w0 := by
        rw [hA hi fun ⟨_, _, e⟩ => by omega]
        simp [w1, wd hi (by simp), ← hlh, hk, deadVal, ddh, em, et, Ne.symm d1]
      rw [bare_sat, hlo, hhi, sa.1, sb.1]
      simp only [mulLo, mulHi, bare, eval_word]
      exact mul_halves _ _

theorem rank_le_sum (l : List WordInfo) : ∀ u, (l.getD u default).rank ≤ (l.map WordInfo.rank).sum := by
  induction l with
  | nil => intro u; cases u <;> exact Nat.le_refl _
  | cons a l ih =>
    intro u
    cases u with
    | zero => simp
    | succ u =>
      simp only [List.getD_cons_succ, List.map_cons, List.sum_cons]
      exact Nat.le_trans (ih u) (Nat.le_add_left _ _)

theorem new_old (h : t.OkWith true c d) {pub : List (BitVec 64)} {w' : Nat → BitVec 64} (hw : d.Sat pub w') :
    ∃ w, c.Sat pub w := by
  obtain ⟨⟨hlen, hpub, hrows, hmuls, -⟩, -⟩ := hw
  obtain ⟨ccalls, cb, -, creads⟩ := h.flatOld
  obtain ⟨-, db, -, -⟩ := h.flatNew
  have rowd : ∀ {r}, r ∈ d.base.andRows → r.Sat w' := fun hr => hrows _ (by simpa [SlabCircuit.allAndRows, db] using hr)
  obtain ⟨w, hA, hB, hC⟩ := fill h (t.info.map WordInfo.rank).sum (oldVal t w')
  have kept : ∀ i, i < c.base.numWords → (t.word i).rank = 0 → w i = oldVal t w' i := fun i hi h0 =>
    hA i fun ⟨_, a, _⟩ => by omega
  have keptOpen : ∀ i, (t.word i).live = true → (t.word i).factor = 0 → keptVal t w' i = w' (t.place i) :=
    fun i l f0 => by simp [keptVal, l, f0]
  have open_ : ∀ i, i < c.base.numWords → (t.word i).live = true → (t.word i).factor = 0 → w i = w' (t.place i) :=
    fun i hi l f0 => by
      rw [kept i hi (h.live_rank hi l), ← keptOpen i l f0]
      simp [oldVal, f0]
  -- a factor's words in the old kernel
  have fac : ∀ g, g < t.factors.length →
      w (t.factor g).f = w' (t.place (t.factor g).f) ∧ w (t.factor g).a = w' (t.place (t.factor g).a) ∧
      w (t.factor g).b = w' (t.place (t.factor g).b) ∧ w (t.factor g).x = w' (t.place (t.factor g).x) ∧
      w (t.factor g).lo₁ =
        BitVec.ofNat 64 ((w' (t.place (t.factor g).f)).toNat * (w' (t.place (t.factor g).a)).toNat) ∧
      w (t.factor g).hi₁ =
        BitVec.ofNat 64 ((w' (t.place (t.factor g).f)).toNat * (w' (t.place (t.factor g).a)).toNat / 2 ^ 64) ∧
      w (t.factor g).lo₂ =
        BitVec.ofNat 64 ((w' (t.place (t.factor g).f)).toNat * (w' (t.place (t.factor g).b)).toNat) ∧
      w (t.factor g).hi₂ =
        BitVec.ofNat 64 ((w' (t.place (t.factor g).f)).toNat * (w' (t.place (t.factor g).b)).toNat / 2 ^ 64) := by
    intro g hg
    obtain ⟨-, -, nd, priv, -, live, gone, -, -, -, -, -⟩ := h.factors g hg
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true] at nd
    obtain ⟨⟨d1, d2, d3⟩, ⟨d4, d5⟩, d6⟩ := nd
    have opf := h.open_word hg (v := (t.factor g).f) (by simp)
    have oa := h.open_word hg (v := (t.factor g).a) (by simp)
    have ob := h.open_word hg (v := (t.factor g).b) (by simp)
    have ox := h.open_word hg (v := (t.factor g).x) (by simp)
    have l1 := live (t.factor g).lo₁ (by simp)
    have h1 := live (t.factor g).hi₁ (by simp)
    have p1 := priv (t.factor g).lo₁ (by simp)
    have p2 := priv (t.factor g).hi₁ (by simp)
    have p3 := priv (t.factor g).lo₂ (by simp)
    have p4 := priv (t.factor g).hi₂ (by simp)
    have g3 := gone (t.factor g).lo₂ (by simp)
    have g4 := gone (t.factor g).hi₂ (by simp)
    have kf := keptOpen _ opf.2.1 opf.2.2
    have ka := keptOpen _ oa.2.1 oa.2.2
    have kb := keptOpen _ ob.2.1 ob.2.2
    refine ⟨open_ _ opf.1 opf.2.1 opf.2.2, open_ _ oa.1 oa.2.1 oa.2.2, open_ _ ob.1 ob.2.1 ob.2.2,
      open_ _ ox.1 ox.2.1 ox.2.2, ?_, ?_, ?_, ?_⟩
    · rw [kept _ l1.1 (h.live_rank l1.1 l1.2)]
      simp [oldVal, p1.2.1, kf, ka]
    · rw [kept _ h1.1 (h.live_rank h1.1 h1.2)]
      simp [oldVal, p2.2.1, Ne.symm d1, kf, ka]
    · rw [kept _ p3.1 g3.2]
      simp [oldVal, p3.2.1, Ne.symm d2, Ne.symm d4, kf, kb]
    · rw [kept _ p4.1 g4.2]
      simp [oldVal, p4.2.1, Ne.symm d3, Ne.symm d5, Ne.symm d6, kf, kb]
  refine ⟨w, ⟨⟨by rw [hlen, h.pubs.1], fun k hk hkw => ?_, fun r hr => ?_, fun m hm => ?_, fun rd hrd => ?_⟩,
    fun b hb => ?_⟩⟩
  · -- the public words
    obtain ⟨lu, fu, e⟩ := (h.pubs.2 k hkw).of (List.getElem?_eq_getElem hkw)
    have hkd : k < d.base.pubIoWords.length := by rw [h.pubs.1]; exact hkw
    have e' : d.base.pubIoWords[k] = t.place c.base.pubIoWords[k] :=
      Option.some.inj ((List.getElem?_eq_getElem hkd).symm.trans e)
    rw [open_ _ (h.bounded.1 _ (List.getElem_mem (h := hkw))) lu fu, ← e']
    exact hpub k hk hkd
  · -- the rows
    have hr' : r ∈ c.base.andRows := by simpa [SlabCircuit.allAndRows, cb] using hr
    obtain ⟨j, ej⟩ := List.mem_iff_getElem?.1 hr'
    obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 ej
    have R := (h.oldRows j hj).of ej
    cases et : t.rowTag[j]? with
    | none => rw [et] at R; exact (R : False).elim
    | some tg =>
    have R := R.of et
    cases tg with
    | kept i =>
      obtain ⟨-, -, ed, pl⟩ := R
      have s := rowd (List.mem_of_getElem? ed)
      rw [renRow_sat] at s
      refine (row_sat_congr fun u hu => ?_).2 s
      exact open_ u (h.row_word hr' hu) (pl u hu).1 (pl u hu).2
    | dead x kind => exact hB j r x kind ej et (rank_le_sum _ _)
    | factorSum g =>
      obtain ⟨hg, e⟩ := R
      have F := h.factors g hg
      have ej' : c.base.andRows[(t.factor g).sum]? = some r := by rw [e]; exact ej
      have os := F.oldSum.of ej'
      obtain ⟨-, -, -, -, hnr, hnm⟩ := F.idx
      have ns := ((F.newSum.of (List.getElem?_eq_getElem hnr)) w').1 (rowd (List.getElem_mem (h := hnr)))
      have nm := (F.newMul.of (List.getElem?_eq_getElem hnm)).1
      have sm := hmuls _ (List.getElem_mem (h := hnm))
      rw [nm, bare_sat, ns] at sm
      obtain ⟨-, -, -, fx, f1, -, f2, -⟩ := fac g hg
      rw [isSum_swap os w, fx, f1, f2, low_add, (halves_of sm).1]
  · -- the products
    obtain ⟨j, ej⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 ej
    have R := (h.oldMuls j hj).of ej
    cases et : t.mulTag[j]? with
    | none => rw [et] at R; exact (R : False).elim
    | some tg =>
    have R := R.of et
    cases tg with
    | kept i =>
      obtain ⟨-, -, ed, pl⟩ := R
      have s := hmuls _ (List.mem_of_getElem? ed)
      rw [renMul_sat] at s
      refine (mul_sat_congr fun u hu => ?_).2 s
      exact open_ u (h.mul_word hm hu) (pl u hu).1 (pl u hu).2
    | deadMul lo hi => exact hC j m lo hi ej et (rank_le_sum _ _)
    | factorM g =>
      obtain ⟨hg, e⟩ := R
      have em' : c.base.mulRows[(t.factor g).m]? = some m := by rw [e]; exact ej
      have bm := (h.factors g hg).oldM.of em'
      obtain ⟨ff, fa, -, -, f1, f2, -, -⟩ := fac g hg
      rw [bm.1, swap_sat, ff, fa, f1, f2]
      exact mul_halves _ _
    | factorN g =>
      obtain ⟨hg, e⟩ := R
      have en' : c.base.mulRows[(t.factor g).n]? = some m := by rw [e]; exact ej
      have bn := (h.factors g hg).oldN.of en'
      obtain ⟨ff, -, fb, -, -, -, f3, f4⟩ := fac g hg
      rw [bn.1, swap_sat, ff, fb, f3, f4]
      exact mul_halves _ _
  · simp [SlabCircuit.allShoutReads, cb, creads] at hrd
  · simp [ccalls] at hb

/-- **Tables the book with the mend accepts keep the statement**: the old and the new kernel have a witness on the
same public words. -/
theorem Tables.Ok.same (h : t.Ok c d) : Same c d := fun _ =>
  ⟨fun ⟨_, hw⟩ => ⟨_, old_new h hw⟩, fun ⟨_, hw⟩ => new_old h hw⟩

end

/-! ## Examples

The kernels of `two_deleted_definitions_of_one_word_are_refused` (`kernel_bounty_port_tests.rs`): words `p0..p3`
public, word `4` private. -/

/-- `(p0 & p1) ^ x = 0`. -/
def rAnd : SlabAndRow := ⟨.word 0, .word 1, .word 4⟩
/-- `x ^ p2 = 0`. -/
def rEq : SlabAndRow := .eqLin (.word 4) (.word 2)
/-- `p3 ^ p0 ^ p1 = 0`. -/
def rXor : SlabAndRow := .eqLin (.word 3) ((SlabLin.word 0).xor (.word 1))

/-- The control: `x` is defined by `rAnd` and read by nothing else. -/
def control : Circuit := ⟨{ numWords := 5, pubIoWords := [0, 1, 2, 3], andRows := [rAnd, rXor] }, []⟩
/-- The altered kernel: `x` is also read by `rEq`, which says `p2 = p0 & p1`. -/
def forged : Circuit := ⟨{ numWords := 5, pubIoWords := [0, 1, 2, 3], andRows := [rAnd, rEq, rXor] }, []⟩
/-- What both are offered for: `p3 = p0 ^ p1` alone. -/
def cheaper : Circuit := ⟨{ numWords := 4, pubIoWords := [0, 1, 2, 3], andRows := [rXor] }, []⟩

def wordsKept : List WordInfo := [⟨true, 0, 0, 0⟩, ⟨true, 1, 0, 0⟩, ⟨true, 2, 0, 0⟩, ⟨true, 3, 0, 0⟩, ⟨false, 0, 1, 0⟩]

def controlTables : Tables :=
  ⟨wordsKept, [.dead 4 .row, .kept 0], [], [.kept 1], [], [.row 0, .row 0, .row 0, .row 0, .row 0], []⟩

/-- The tables for the altered kernel: both rows are tagged `(Dead, 4)`; `dead_def[4]` names row `0`. -/
def forgedTables : Tables :=
  ⟨wordsKept, [.dead 4 .row, .dead 4 .row, .kept 0], [], [.kept 2], [], [.row 0, .row 0, .row 0, .row 0, .row 0], []⟩

theorem noFactors {c d : Circuit} {t : Tables} (h : t.factors = []) : ∀ g < t.factors.length, FactorOk c d t g (t.factor g) :=
  fun g hg => by rw [h] at hg; exact absurd hg (Nat.not_lt_zero g)

theorem control_ok : controlTables.Ok control cheaper :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, noFactors rfl⟩

/-- Change just the reverse pointer of the kept row. -/
theorem changed_back_refused :
    ¬ ({controlTables with rowBack := [.kept 0]} : Tables).Ok control cheaper := by
  intro h
  have bad := (h.newRows 0 (by decide)).of (rfl : (some (Back.kept 0)) = some (.kept 0))
  exact absurd bad.2 (by decide)

theorem control_same : Same control cheaper := control_ok.same

/-- Without the mend the forged tables pass. -/
theorem forged_okWithout : forgedTables.OkWith false forged cheaper :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, noFactors rfl⟩

/-- With it they fail, and at that clause: row `1` is deleted as the definition of word `4`, which `dead_def` says
row `0` is. -/
theorem forged_fails_at_mend : ¬ forgedTables.Ok forged cheaper := fun h => by
  have R := (h.oldRows 1 (by decide)).of (rfl : forged.base.andRows[1]? = some rEq)
  obtain ⟨-, -, hmend, -⟩ := R.of (rfl : forgedTables.rowTag[1]? = some (.dead 4 .row))
  exact absurd (hmend rfl) (by decide)

theorem rAnd_sat (w : Nat → BitVec 64) : rAnd.Sat w ↔ w 4 = w 0 &&& w 1 := by
  simp only [rAnd, SlabAndRow.Sat, eval_word, BitVec.xor_eq_zero_iff]
  exact eq_comm

theorem rEq_sat (w : Nat → BitVec 64) : rEq.Sat w ↔ w 4 = w 2 := by
  unfold rEq; rw [eqLin_sat_iff, eval_word, eval_word]

theorem rXor_sat (w : Nat → BitVec 64) : rXor.Sat w ↔ w 3 = w 0 ^^^ w 1 := by
  unfold rXor; rw [eqLin_sat_iff, eval_word, eval_xor, eval_word, eval_word]

def pub1100 : List (BitVec 64) := [1#64, 1#64, 0#64, 0#64]
def wit1100 (i : Nat) : BitVec 64 := pub1100.getD i 0#64

/-- At `(1, 1, 0, 0)` the forged kernel has no witness (it asserts `p2 = p0 & p1`) and the cheaper one has. -/
theorem forged_not_same : ¬ Same forged cheaper := fun h => by
  have hv : cheaper.Sat pub1100 wit1100 := by
    refine ⟨⟨rfl, fun k hk _ => ?_, fun r hr => ?_, fun m hm => ?_, fun rd hrd => ?_⟩, fun b hb => ?_⟩
    · rcases k with _ | _ | _ | _ | k
      all_goals first | rfl | (have : pub1100.length = 4 := rfl; omega)
    · have : r = rXor := by simpa [cheaper, SlabCircuit.allAndRows] using hr
      rw [this, rXor_sat]
      exact (by decide : (0#64 : BitVec 64) = 1#64 ^^^ 1#64)
    · simp [cheaper] at hm
    · simp [cheaper, SlabCircuit.allShoutReads] at hrd
    · simp [cheaper] at hb
  obtain ⟨w, ⟨⟨-, hpub, hrows, -⟩, -⟩⟩ := (h pub1100).2 ⟨wit1100, hv⟩
  have e0 : w 0 = 1#64 := hpub 0 (by decide) (by decide)
  have e1 : w 1 = 1#64 := hpub 1 (by decide) (by decide)
  have e2 : w 2 = 0#64 := hpub 2 (by decide) (by decide)
  have s0 := (rAnd_sat w).1 (hrows rAnd (by simp [forged, SlabCircuit.allAndRows]))
  have s1 := (rEq_sat w).1 (hrows rEq (by simp [forged, SlabCircuit.allAndRows]))
  rw [e0, e1] at s0
  rw [s0, e2] at s1
  exact absurd s1 (by decide)

/-- **The mend is load-bearing**: the book without it accepts tables of two kernels that are not `Same`. -/
theorem unmended_not_sound : ¬ ∀ (c d : Circuit) (t : Tables), t.OkWith false c d → Same c d :=
  fun H => forged_not_same (H forged cheaper forgedTables forged_okWithout)

/-! A `Factor`: `x = f * a + f * b` (low halves) becomes `s = a + b`, `x = f * s`. Words `f, a, b, x` (`0..3`)
public; `lo₁ hi₁ lo₂ hi₂` are `4..7`, of which `lo₁, hi₁` stay as `s` and the high half of `f * s`. -/

def sumOf (u v z : Nat) : SlabAndRow := sumRow (.word u) (.word v) (sl1 u) (sl1 v) false z

theorem sumOf_isSum (u v z : Nat) : IsSum (sumOf u v z) u v z := fun w => by
  unfold sumOf
  rw [sumRow_sat (x := .word u) (y := .word v) (x1 := sl1 u) (y1 := sl1 v) (k := false) (z := z) (w := w)
    (by rw [eval_sl1, eval_word]) (by rw [eval_sl1, eval_word]), eval_word, eval_word]
  simp [bit]

def factorOld : Circuit :=
  ⟨{ numWords := 8, pubIoWords := [0, 1, 2, 3], andRows := [sumOf 4 6 3], mulRows := [bare 0 1 4 5, bare 0 2 6 7] }, []⟩

def factorNew : Circuit :=
  ⟨{ numWords := 6, pubIoWords := [0, 1, 2, 3], andRows := [sumOf 1 2 4], mulRows := [bare 0 4 3 5] }, []⟩

def factorTables : Tables :=
  ⟨[⟨true, 0, 0, 0⟩, ⟨true, 1, 0, 0⟩, ⟨true, 2, 0, 0⟩, ⟨true, 3, 0, 0⟩, ⟨true, 4, 0, 1⟩, ⟨true, 5, 0, 1⟩,
      ⟨false, 0, 0, 1⟩, ⟨false, 0, 0, 1⟩],
    [.factorSum 0], [.factorM 0, .factorN 0], [.factor 0], [.factor 0], [],
    [{ m := 0, n := 1, sum := 0, nr := 0, nm := 0, f := 0, a := 1, b := 2, lo₁ := 4, hi₁ := 5, lo₂ := 6, hi₂ := 7, x := 3,
       swapM := false, swapN := false, swapS := false }]⟩

theorem factor_ok : factorTables.Ok factorOld factorNew := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro g hg
  have hg0 : g = 0 := by simpa [factorTables] using hg
  subst hg0
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, sumOf_isSum 4 6 3, sumOf_isSum 1 2 4,
    by decide +kernel⟩

theorem factor_same : Same factorOld factorNew := factor_ok.same

#assert_std_axioms Tables.Ok.same old_new new_old fill control_same changed_back_refused forged_fails_at_mend forged_not_same
  unmended_not_sound factor_same

end Dsig.Compiler.SlabSupercompileTables
