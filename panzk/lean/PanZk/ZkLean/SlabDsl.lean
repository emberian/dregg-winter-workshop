/-
# PanZk.ZkLean.SlabDsl — a verified row-program compiler onto `SlabCircuit`

A *row program* describes the local check of one entry of a witness-slice table: a list of reads
(table, address) and a list of alternative *kinds*, each a list of arithmetic atoms
(`=`, `≤`, `<`, `+`) over the entry's fields, the words returned by the reads, constants and the
entry's own index (`Sym.me`). `compileProg` turns one program at one `Place` into `SlabAndRow`s
and `ShoutReadRow`s, and no multiplication rows; `compileProg_sound` proves that if those rows
are satisfied then every read returned the addressed table entry and some kind has all of its
atoms true over the naturals.

The rows are evaluated in a witness `v` while tables are read from `w` (`ShoutReadRow.SatIn`).
For a flat circuit `v = w`; for a `UniformRowBlock` `v` is one instance's view, which is how one
compiled template serves every entry of a table.

Gadgets (all from `Dsig.Compiler.SlabDsl` / `Dsig.Compiler.SlabGadgets`, one AND row each):
* kind selectors `s_i` are forced into `{0, 2^64-1}` by `s = s >>>ₛ 63` (`boolRow`), and their XOR
  to `2^64-1` (`oneRow`), so at least one selector is all-ones;
* an atom of kind `i` is gated by `s_i`: equality is `s_i &&& (a ^^^ b) = 0`;
* comparisons and sums of a kind are routed into shared *slots* of three words: `x < y` and
  `x ≤ y` are a carry word and its top bit (`SlabDsl.Atom.compile`), `x + y = z` is the two
  no-overflow adder rows (`addNoOverflowRows`); unselected kinds leave their slots at trivially
  true values;
* the common atoms compile through `SlabDsl.Atom.compile .always` with one carry word each.
-/
import Dsig.Compiler.SlabDsl

namespace PanZk.ZkLean.Slab

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabDsl (boolRow oneRow selSum boolRow_sound oneRow_sound selSum_zero)

set_option autoImplicit false

/-! ## Operands -/

/-- A resolved operand: a witness word or a constant. -/
inductive Op where
  | word (i : Nat)
  | const (n : Nat)
  deriving DecidableEq, Repr, Inhabited

def Op.lin : Op → SlabLin
  | .word i => SlabLin.word i
  | .const n => SlabLin.const (BitVec.ofNat 64 n)

/-- The same operand in `Dsig.Compiler.SlabDsl`. -/
def Op.toD : Op → Dsig.Compiler.SlabDsl.Op
  | .word i => .word i
  | .const n => .const (BitVec.ofNat 64 n)

theorem Op.lin_toD (o : Op) : o.toD.lin = o.lin := by cases o <;> rfl

def Op.val (w : Nat → BitVec 64) (o : Op) : Nat := (o.lin.eval w).toNat

theorem Op.val_toD (o : Op) (w : Nat → BitVec 64) : (o.toD.val w).toNat = o.val w := by
  simp only [Dsig.Compiler.SlabDsl.Op.val, Op.lin_toD, Op.val]

@[simp] theorem Op.val_const (n : Nat) (w : Nat → BitVec 64) : (Op.const n).val w = n % 2 ^ 64 := by
  simp [Op.val, Op.lin, eval_const]

@[simp] theorem Op.val_word (i : Nat) (w : Nat → BitVec 64) : (Op.word i).val w = (w i).toNat := by
  simp [Op.val, Op.lin, eval_word]

/-! ## Gated equality -/

/-- `g = 2^64-1 → a = b`. -/
def eqRow (g : SlabLin) (a b : Op) : SlabAndRow := ⟨g, a.lin.xor b.lin, SlabLin.zero⟩

theorem eqRow_sound (g : SlabLin) (a b : Op) (w : Nat → BitVec 64) (h : (eqRow g a b).Sat w)
    (hg : g.eval w = BitVec.allOnes 64) : a.val w = b.val w := by
  simp only [eqRow, SlabAndRow.Sat, eval_xor, eval_zero, hg, BitVec.allOnes_and,
    BitVec.xor_zero] at h
  unfold Op.val
  rw [BitVec.xor_eq_zero_iff] at h
  rw [h]

/-! ## Row programs -/

/-- A symbolic operand of a row program. -/
inductive Sym where
  /-- Field `j` of the entry being checked. -/
  | f (j : Nat)
  /-- Component `j` of the word tuple returned by read slot `k`. -/
  | rd (k j : Nat)
  /-- Free address word `k` (pinned by the atoms of the selected kind). -/
  | ra (k : Nat)
  | c (n : Nat)
  /-- The index of the entry being checked. -/
  | me
  deriving DecidableEq, Repr, Inhabited

inductive Atom where
  | eq (a b : Sym)
  | le (a b : Sym)
  | lt (a b : Sym)
  | add (a b c : Sym)
  deriving DecidableEq, Repr, Inhabited

def Atom.holds (ρ : Sym → Nat) : Atom → Prop
  | .eq a b => ρ a = ρ b
  | .le a b => ρ a ≤ ρ b
  | .lt a b => ρ a < ρ b
  | .add a b c => ρ a + ρ b = ρ c

structure ReadSlot where
  table : Nat
  addr : Sym
  deriving DecidableEq, Repr, Inhabited

/-- The local check of one table entry. -/
structure Prog where
  reads : List ReadSlot
  nra : Nat
  /-- Atoms every instance satisfies, whichever kind is selected. -/
  common : List Atom
  kinds : List (List Atom)
  deriving Repr, Inhabited

/-- Tuple width of table `t`. -/
def twOf (tables : List ShoutTableDecl) (t : Nat) : Nat :=
  ((tables[t]?).map (·.tupleWords)).getD 0

/-- Temporary words a common atom uses: the carry word of a comparison or sum. -/
def Atom.need : Atom → Nat
  | .eq _ _ => 0
  | _ => 1

def atomsNeed (as : List Atom) : Nat := (as.map Atom.need).sum

/-- Gadget class: `0` lt, `1` le, `2` add, `3` none. -/
def Atom.cls : Atom → Nat
  | .lt _ _ => 0
  | .le _ _ => 1
  | .add _ _ _ => 2
  | .eq _ _ => 3

def cnt (τ : Nat) : List Atom → Nat
  | [] => 0
  | a :: as => (if a.cls = τ then 1 else 0) + cnt τ as

def maxOf (l : List Nat) : Nat := l.foldl max 0

theorem le_foldl_max : ∀ (l : List Nat) (x init : Nat), x ∈ l ∨ x ≤ init → x ≤ l.foldl max init
  | [], x, init, h => by simpa using h
  | y :: l, x, init, h => by
      simp only [List.foldl_cons]
      apply le_foldl_max l x (max init y)
      rcases h with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr (Nat.le_max_right _ _)
        · exact .inl h
      · exact .inr (Nat.le_trans h (Nat.le_max_left _ _))

theorem le_maxOf {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ maxOf l := le_foldl_max l x 0 (.inl h)

/-- Shared gadget slots of class `τ`: as many as the most demanding kind. -/
def Prog.nslot (P : Prog) (τ : Nat) : Nat := maxOf (P.kinds.map (cnt τ))

def Prog.rdOff (tables : List ShoutTableDecl) (P : Prog) (k : Nat) : Nat :=
  ((P.reads.take k).map (fun s => twOf tables s.table)).sum

def Prog.rdTotal (tables : List ShoutTableDecl) (P : Prog) : Nat := P.rdOff tables P.reads.length

/-- Auxiliary words of one instance: selectors, the kind word, free addresses, read values,
temporaries of the common atoms, and the shared gadget slots (three words each). -/
def Prog.auxWidth (tables : List ShoutTableDecl) (P : Prog) : Nat :=
  P.kinds.length + 1 + P.nra + P.rdTotal tables + atomsNeed P.common +
    (P.nslot 0 + P.nslot 1 + P.nslot 2) * 3

/-- Where one instance lives: its entry's field words, its auxiliary words, and its own index. -/
structure Place where
  field : Nat
  aux : Nat
  me : Op
  deriving DecidableEq, Repr, Inhabited

def Place.sel (pl : Place) (i : Nat) : Nat := pl.aux + i

def Place.base (P : Prog) (pl : Place) : Nat := pl.aux + P.kinds.length + 1

def Place.resolve (tables : List ShoutTableDecl) (P : Prog) (pl : Place) : Sym → Op
  | .f j => .word (pl.field + j)
  | .rd k j => .word (pl.base P + P.nra + P.rdOff tables k + j)
  | .ra k => .word (pl.base P + k)
  | .c n => .const n
  | .me => pl.me

def Place.cbase (tables : List ShoutTableDecl) (P : Prog) (pl : Place) : Nat :=
  pl.base P + P.nra + P.rdTotal tables

/-- The carry word of common atom `m`. -/
def Place.temp (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (m : Nat) : Nat :=
  pl.cbase tables P + atomsNeed (P.common.take m)

/-- Word `t` of slot `m` of class `τ`. -/
def Place.slotWord (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (τ m t : Nat) : Nat :=
  let b := pl.cbase tables P + atomsNeed P.common
  if τ = 0 then b + m * 3 + t
  else if τ = 1 then b + P.nslot 0 * 3 + m * 3 + t
  else b + (P.nslot 0 + P.nslot 1) * 3 + m * 3 + t

/-- An operand location: a symbol, the kind word, or word `t` of gadget slot `m` of class `τ`. -/
inductive Loc where
  | s (x : Sym)
  | kap
  | slot (τ m t : Nat)
  deriving DecidableEq, Repr, Inhabited

def Place.loc (tables : List ShoutTableDecl) (P : Prog) (pl : Place) : Loc → Op
  | .s x => pl.resolve tables P x
  | .kap => .word (pl.aux + P.kinds.length)
  | .slot τ m t => .word (pl.slotWord tables P τ m t)

/-! ### Common atoms: one `SlabDsl` atom each -/

def Atom.toD (R : Sym → Op) : Atom → Dsig.Compiler.SlabDsl.Atom
  | .eq a b => .eq (R a).toD (R b).toD
  | .le a b => .le (R a).toD (R b).toD
  | .lt a b => .lt (R a).toD (R b).toD
  | .add a b c => .add (R a).toD (R b).toD (R c).toD

/-- Rows of one ungated atom with carry word `e`. -/
def atomRows (R : Sym → Op) (e : Nat) (a : Atom) : List SlabAndRow :=
  ((a.toD R).compile .always e).1

theorem atomRows_sound (R : Sym → Op) (e : Nat) (a : Atom) (w : Nat → BitVec 64)
    (hand : ∀ r ∈ atomRows R e a, r.Sat w) : a.holds (fun s => (R s).val w) := by
  have hs : ∀ rd ∈ ((a.toD R).compile .always e).2, rd.Sat [] w := by
    cases a <;> simp [Atom.toD, Dsig.Compiler.SlabDsl.Atom.compile]
  have h := Dsig.Compiler.SlabDsl.Atom.compile_sound .always e (a.toD R) [] w hand hs trivial
  cases a with
  | eq x y =>
    have := congrArg BitVec.toNat h
    simpa only [Atom.holds, Op.val_toD] using this
  | le x y => simpa only [Atom.toD, Dsig.Compiler.SlabDsl.Atom.Holds, Atom.holds, Op.val_toD] using h
  | lt x y => simpa only [Atom.toD, Dsig.Compiler.SlabDsl.Atom.Holds, Atom.holds, Op.val_toD] using h
  | add x y z => simpa only [Atom.toD, Dsig.Compiler.SlabDsl.Atom.Holds, Atom.holds, Op.val_toD] using h

/-! ### Kinds: equalities gated by selectors, comparisons through shared slots -/

/-- The equalities of a kind's atoms: an equation is itself; the `m`-th comparison or sum of a
class routes its operands into slot `m` of that class. -/
def pairsOf : List Atom → Nat → Nat → Nat → List (Loc × Loc)
  | [], _, _, _ => []
  | .eq a b :: as, l, e, d => (.s a, .s b) :: pairsOf as l e d
  | .lt a b :: as, l, e, d => (.slot 0 l 0, .s a) :: (.slot 0 l 1, .s b) :: pairsOf as (l + 1) e d
  | .le a b :: as, l, e, d => (.slot 1 e 0, .s a) :: (.slot 1 e 1, .s b) :: pairsOf as l (e + 1) d
  | .add a b c :: as, l, e, d =>
    (.slot 2 d 0, .s a) :: (.slot 2 d 1, .s b) :: (.slot 2 d 2, .s c) :: pairsOf as l e (d + 1)

/-- Kind `i` also pins the kind word to `i`. -/
def kindPairs (i : Nat) (as : List Atom) : List (Loc × Loc) := (.kap, .s (.c i)) :: pairsOf as 0 0 0

def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ dedup xs then dedup xs else x :: dedup xs

theorem mem_dedup {α : Type} [DecidableEq α] {x : α} : ∀ {l : List α}, x ∈ dedup l ↔ x ∈ l
  | [] => by simp [dedup]
  | y :: l => by
      unfold dedup
      have ih := @mem_dedup α _ x l
      split
      · rename_i h
        constructor
        · intro hx; exact List.mem_cons_of_mem _ (ih.1 hx)
        · intro hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact h
          · exact ih.2 hx
      · simp [ih]

def allPairs (kinds : List (List Atom)) : List (Loc × Loc) :=
  ((List.range kinds.length).map (fun j => kindPairs j (kinds.getD j []))).flatten

/-- Each distinct equality with the kinds that need it. -/
def gated (kinds : List (List Atom)) : List ((Loc × Loc) × List Nat) :=
  (dedup (allPairs kinds)).map (fun p =>
    (p, (List.range kinds.length).filter (fun j => decide (p ∈ kindPairs j (kinds.getD j [])))))

/-- `x < y` in slot `m`: carry word `t = 2`. -/
def ltPart (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (m : Nat) : List SlabAndRow :=
  ((Dsig.Compiler.SlabDsl.Atom.lt (.word (pl.slotWord tables P 0 m 0))
    (.word (pl.slotWord tables P 0 m 1))).compile .always (pl.slotWord tables P 0 m 2)).1

/-- `x ≤ y` in slot `m`: carry word `t = 2`. -/
def lePart (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (m : Nat) : List SlabAndRow :=
  ((Dsig.Compiler.SlabDsl.Atom.le (.word (pl.slotWord tables P 1 m 0))
    (.word (pl.slotWord tables P 1 m 1))).compile .always (pl.slotWord tables P 1 m 2)).1

/-- `x + y = z` in slot `m`, without wraparound. -/
def adPart (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (m : Nat) : List SlabAndRow :=
  addNoOverflowRows (pl.slotWord tables P 2 m 0) (pl.slotWord tables P 2 m 1)
    (pl.slotWord tables P 2 m 2)

def slotParts (tables : List ShoutTableDecl) (P : Prog) (pl : Place) : List (List SlabAndRow) :=
  (List.range (P.nslot 0)).map (ltPart tables P pl) ++
    (List.range (P.nslot 1)).map (lePart tables P pl) ++
    (List.range (P.nslot 2)).map (adPart tables P pl)

def slotRows (tables : List ShoutTableDecl) (P : Prog) (pl : Place) : List SlabAndRow :=
  (slotParts tables P pl).flatten

theorem slotRows_sound (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (w : Nat → BitVec 64)
    (hand : ∀ r ∈ slotRows tables P pl, r.Sat w) :
    let L := pl.loc tables P
    (∀ m < P.nslot 0, (L (.slot 0 m 0)).val w < (L (.slot 0 m 1)).val w) ∧
    (∀ m < P.nslot 1, (L (.slot 1 m 0)).val w ≤ (L (.slot 1 m 1)).val w) ∧
    (∀ m < P.nslot 2, (L (.slot 2 m 0)).val w + (L (.slot 2 m 1)).val w = (L (.slot 2 m 2)).val w) := by
  have H : ∀ x ∈ slotParts tables P pl, ∀ r ∈ x, r.Sat w := fun x hx r hr =>
    hand r (List.mem_flatten.2 ⟨x, hx, hr⟩)
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
  · have hx : ltPart tables P pl m ∈ slotParts tables P pl :=
      List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩))))
    have h := Dsig.Compiler.SlabDsl.Atom.compile_sound .always _ _ [] w (H _ hx)
      (by simp [Dsig.Compiler.SlabDsl.Atom.compile]) trivial
    simpa [Dsig.Compiler.SlabDsl.Atom.Holds, Dsig.Compiler.SlabDsl.Op.val,
      Dsig.Compiler.SlabDsl.Op.lin, Place.loc, Op.val, Op.lin] using h
  · have hx : lePart tables P pl m ∈ slotParts tables P pl :=
      List.mem_append.2 (.inl (List.mem_append.2 (.inr (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩))))
    have h := Dsig.Compiler.SlabDsl.Atom.compile_sound .always _ _ [] w (H _ hx)
      (by simp [Dsig.Compiler.SlabDsl.Atom.compile]) trivial
    simpa [Dsig.Compiler.SlabDsl.Atom.Holds, Dsig.Compiler.SlabDsl.Op.val,
      Dsig.Compiler.SlabDsl.Op.lin, Place.loc, Op.val, Op.lin] using h
  · have hx : adPart tables P pl m ∈ slotParts tables P pl :=
      List.mem_append.2 (.inr (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩))
    have h := (addNoOverflowRows_sat_iff w _ _ _).1 (H _ hx)
    simpa [Place.loc, Op.val, Op.lin, eval_word] using h

theorem pairsOf_sound (L : Loc → Op) (w : Nat → BitVec 64) : ∀ (as : List Atom) (l e d : Nat),
    (∀ p ∈ pairsOf as l e d, (L p.1).val w = (L p.2).val w) →
    (∀ m, m < l + cnt 0 as → (L (.slot 0 m 0)).val w < (L (.slot 0 m 1)).val w) →
    (∀ m, m < e + cnt 1 as → (L (.slot 1 m 0)).val w ≤ (L (.slot 1 m 1)).val w) →
    (∀ m, m < d + cnt 2 as →
      (L (.slot 2 m 0)).val w + (L (.slot 2 m 1)).val w = (L (.slot 2 m 2)).val w) →
    ∀ a ∈ as, a.holds (fun s => (L (.s s)).val w)
  | [], _, _, _, _, _, _, _ => by simp
  | a :: as, l, e, d, hp, hlt, hle, had => by
    intro x hx
    cases a with
    | eq u v =>
      simp only [pairsOf, List.mem_cons, forall_eq_or_imp] at hp
      simp only [cnt, Atom.cls] at hlt hle had
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hp.1
      · exact pairsOf_sound L w as l e d hp.2 (fun m hm => hlt m (by simpa using hm))
          (fun m hm => hle m (by simpa using hm)) (fun m hm => had m (by simpa using hm)) x hx
    | lt u v =>
      simp only [pairsOf, List.mem_cons, forall_eq_or_imp] at hp
      simp only [cnt, Atom.cls] at hlt hle had
      rcases List.mem_cons.1 hx with rfl | hx
      · have := hlt l (by simp; omega)
        simp only [Atom.holds]; rw [← hp.1, ← hp.2.1]; exact this
      · exact pairsOf_sound L w as (l + 1) e d hp.2.2 (fun m hm => hlt m (by simp; omega))
          (fun m hm => hle m (by simpa using hm)) (fun m hm => had m (by simpa using hm)) x hx
    | le u v =>
      simp only [pairsOf, List.mem_cons, forall_eq_or_imp] at hp
      simp only [cnt, Atom.cls] at hlt hle had
      rcases List.mem_cons.1 hx with rfl | hx
      · have := hle e (by simp; omega)
        simp only [Atom.holds]; rw [← hp.1, ← hp.2.1]; exact this
      · exact pairsOf_sound L w as l (e + 1) d hp.2.2 (fun m hm => hlt m (by simpa using hm))
          (fun m hm => hle m (by simp; omega)) (fun m hm => had m (by simpa using hm)) x hx
    | add u v z =>
      simp only [pairsOf, List.mem_cons, forall_eq_or_imp] at hp
      simp only [cnt, Atom.cls] at hlt hle had
      rcases List.mem_cons.1 hx with rfl | hx
      · have := had d (by simp; omega)
        simp only [Atom.holds]; rw [← hp.1, ← hp.2.1, ← hp.2.2.1]; exact this
      · exact pairsOf_sound L w as l e (d + 1) hp.2.2.2 (fun m hm => hlt m (by simpa using hm))
          (fun m hm => hle m (by simpa using hm)) (fun m hm => had m (by simp; omega)) x hx

theorem kap_not_mem_pairsOf : ∀ (as : List Atom) (l e d : Nat) (y : Loc), (Loc.kap, y) ∉ pairsOf as l e d
  | [], _, _, _, _ => by simp [pairsOf]
  | .eq _ _ :: as, l, e, d, y => by simp [pairsOf, kap_not_mem_pairsOf as l e d y]
  | .lt _ _ :: as, l, e, d, y => by simp [pairsOf, kap_not_mem_pairsOf as (l + 1) e d y]
  | .le _ _ :: as, l, e, d, y => by simp [pairsOf, kap_not_mem_pairsOf as l (e + 1) d y]
  | .add _ _ _ :: as, l, e, d, y => by simp [pairsOf, kap_not_mem_pairsOf as l e (d + 1) y]

theorem kap_mem_kindPairs {i j : Nat} {as : List Atom} (h : (Loc.kap, Loc.s (.c i)) ∈ kindPairs j as) :
    i = j := by
  simp only [kindPairs, List.mem_cons, Prod.mk.injEq, Loc.s.injEq, Sym.c.injEq, true_and] at h
  rcases h with h | h
  · exact h
  · exact absurd h (kap_not_mem_pairsOf as 0 0 0 _)

/-- XOR of selectors is all-ones when exactly the selected one is. -/
theorem selSum_one (w : Nat → BitVec 64) (sel : Nat → Nat) (i : Nat) : ∀ (S : List Nat), S.Nodup → i ∈ S →
    (∀ j ∈ S, j ≠ i → w (sel j) = 0#64) → w (sel i) = BitVec.allOnes 64 →
    (selSum (S.map sel)).eval w = BitVec.allOnes 64
  | [], _, hi, _, _ => by simp at hi
  | j :: S, hnd, hi, hz, h1 => by
      obtain ⟨hjS, hnd⟩ := List.nodup_cons.1 hnd
      have e : ∀ T : List Nat, (selSum T).eval w = termsXor w (T.map (fun i => (i, SlabShiftOp.id))) :=
        fun T => by rw [eval_eq]; exact BitVec.zero_xor
      rw [e, List.map_cons, List.map_cons, termsXor_cons, eval_id, ← e]
      by_cases hji : j = i
      · subst hji
        rw [selSum_zero w _ (fun k hk => by
            obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
            exact hz k' (.tail _ hk') (fun h => hjS (h ▸ hk'))), h1, BitVec.xor_zero]
      · have hiS : i ∈ S := by
          rcases List.mem_cons.1 hi with h | h
          · exact absurd h.symm hji
          · exact h
        rw [hz j (.head _) hji, BitVec.zero_xor]
        exact selSum_one w sel i S hnd hiS (fun k hk => hz k (.tail _ hk)) h1

/-- The value of a symbol under a witness. -/
def Place.val (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (w : Nat → BitVec 64) (s : Sym) :
    Nat :=
  (pl.resolve tables P s).val w

/-- Rows of the common atoms. -/
def commonRows (tables : List ShoutTableDecl) (P : Prog) (pl : Place) : List SlabAndRow :=
  (P.common.zipIdx.map (fun am => atomRows (pl.resolve tables P) (pl.temp tables P am.2) am.1)).flatten

theorem commonRows_sound (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (w : Nat → BitVec 64)
    (hand : ∀ r ∈ commonRows tables P pl, r.Sat w) :
    ∀ a ∈ P.common, Atom.holds (pl.val tables P w) a := by
  intro a ha
  obtain ⟨m, hm⟩ : ∃ m, (a, m) ∈ P.common.zipIdx := by
    obtain ⟨m, hm, he⟩ := List.getElem_of_mem ha
    exact ⟨m, List.mem_iff_getElem.2 ⟨m, by simpa using hm, by simp [he]⟩⟩
  have hmem : atomRows (pl.resolve tables P) (pl.temp tables P m) a ∈
      P.common.zipIdx.map (fun am => atomRows (pl.resolve tables P) (pl.temp tables P am.2) am.1) :=
    List.mem_map.2 ⟨(a, m), hm, rfl⟩
  exact atomRows_sound _ _ a w (fun r hr => hand r (List.mem_flatten.2 ⟨_, hmem, hr⟩))

def readRow (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (k : Nat) (s : ReadSlot) :
    ShoutReadRow :=
  ⟨s.table, (pl.resolve tables P s.addr).lin,
    (List.range (twOf tables s.table)).map (fun j => (pl.resolve tables P (.rd k j)).lin)⟩

/-- All rows of one program instance, given the gated equalities `G = gated P.kinds`. -/
def compileProg (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (G : List ((Loc × Loc) × List Nat)) :
    List SlabAndRow × List ShoutReadRow :=
  let L := pl.loc tables P
  let sels := (List.range P.kinds.length).map pl.sel
  let eqs := G.map (fun g => eqRow (selSum (g.2.map pl.sel)) (L g.1.1) (L g.1.2))
  (sels.map boolRow ++ [oneRow sels] ++ eqs ++ slotRows tables P pl ++ commonRows tables P pl,
   P.reads.zipIdx.map (fun sk => readRow tables P pl sk.2 sk.1))

/-- What a satisfied read slot says: operands from `v`, the table from `w`. -/
def ReadOk (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (v w : Nat → BitVec 64) (k : Nat)
    (s : ReadSlot) : Prop :=
  ∃ decl, tables[s.table]? = some decl ∧
    pl.val tables P v s.addr < 2 ^ decl.addrBits ∧
    ∀ j < decl.tupleWords,
      pl.val tables P v (.rd k j) = (decl.entryWord w (pl.val tables P v s.addr) j).toNat

theorem readRow_sound (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (k : Nat) (s : ReadSlot)
    (v w : Nat → BitVec 64) (h : (readRow tables P pl k s).SatIn tables v w) :
    ReadOk tables P pl v w k s := by
  obtain ⟨decl, hd, hlen, haddr, hvals⟩ := h
  refine ⟨decl, hd, haddr, ?_⟩
  intro j hj
  have hj' : j < ((List.range (twOf tables s.table)).map
      (fun j => (pl.resolve tables P (.rd k j)).lin)).length := by
    simp only [readRow] at hlen; rw [hlen]; exact hj
  have := hvals j hj'
  simp only [readRow, List.getElem_map, List.getElem_range] at this
  unfold Place.val Op.val
  rw [this]

theorem gated_mem (kinds : List (List Atom)) {i : Nat} (hi : i < kinds.length) {p : Loc × Loc}
    (hp : p ∈ kindPairs i (kinds.getD i [])) :
    (p, (List.range kinds.length).filter (fun j => decide (p ∈ kindPairs j (kinds.getD j [])))) ∈ gated kinds :=
  List.mem_map.2 ⟨p, mem_dedup.2 (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, hp⟩), rfl⟩

/-- **Soundness of one compiled program instance**: every read returned the addressed entry, the
common atoms hold, and some kind has all of its atoms true. The rows are evaluated in `v`, the
tables read from `w`. -/
theorem compileProg_sound (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (v w : Nat → BitVec 64)
    (G : List ((Loc × Loc) × List Nat)) (hG : G = gated P.kinds) (hn : P.kinds.length < 2 ^ 64)
    (hand : ∀ r ∈ (compileProg tables P pl G).1, r.Sat v)
    (hrd : ∀ r ∈ (compileProg tables P pl G).2, r.SatIn tables v w) :
    (∀ k (s : ReadSlot), P.reads[k]? = some s → ReadOk tables P pl v w k s) ∧
    (∀ a ∈ P.common, Atom.holds (pl.val tables P v) a) ∧
    ∃ i : Nat, ∃ atoms : List Atom, P.kinds[i]? = some atoms ∧ ∀ a ∈ atoms, a.holds (pl.val tables P v) := by
  subst hG
  simp only [compileProg, List.mem_append, List.mem_singleton] at hand
  refine ⟨?_, ?_, ?_⟩
  · intro k s hk
    apply readRow_sound
    apply hrd
    simp only [compileProg]
    exact List.mem_map.2 ⟨(s, k), List.mem_iff_getElem?.2 ⟨k, by simp [List.getElem?_zipIdx, hk]⟩, rfl⟩
  · exact commonRows_sound tables P pl v (fun r hr => hand r (.inr hr))
  · have hbool : ∀ i ∈ (List.range P.kinds.length).map pl.sel, v i = 0#64 ∨ v i = BitVec.allOnes 64 :=
      fun i hi => boolRow_sound i v (hand _ (.inl (.inl (.inl (.inl (List.mem_map.2 ⟨i, hi, rfl⟩))))))
    obtain ⟨si, hsi, hsel⟩ := oneRow_sound _ v (hand _ (.inl (.inl (.inl (.inr rfl))))) hbool
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hsi
    have hi' : i < P.kinds.length := List.mem_range.1 hi
    have heq : ∀ g ∈ gated P.kinds, (selSum (g.2.map pl.sel)).eval v = BitVec.allOnes 64 →
        (pl.loc tables P g.1.1).val v = (pl.loc tables P g.1.2).val v := fun g hg hgate =>
      eqRow_sound _ _ _ v (hand _ (.inl (.inl (.inr (List.mem_map.2 ⟨g, hg, rfl⟩))))) hgate
    -- the kind word is the index of every selected kind
    have hkap : ∀ j < P.kinds.length, v (pl.sel j) = BitVec.allOnes 64 →
        (pl.loc tables P .kap).val v = j % 2 ^ 64 := by
      intro j hj hs
      have hm := gated_mem P.kinds hj (p := (.kap, .s (.c j))) (by simp [kindPairs])
      have := heq _ hm (selSum_one v pl.sel j _ (List.nodup_range.filter _)
        (List.mem_filter.2 ⟨List.mem_range.2 hj, by simp [kindPairs]⟩)
        (fun k hk hne => absurd (kap_mem_kindPairs (by simpa using (List.mem_filter.1 hk).2)).symm hne) hs)
      simpa [Place.loc, Place.resolve] using this
    have huniq : ∀ j < P.kinds.length, j ≠ i → v (pl.sel j) = 0#64 := by
      intro j hj hne
      rcases hbool _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩) with h | h
      · exact h
      · have e1 := hkap j hj h; have e2 := hkap i hi' hsel
        rw [e1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e2
        exact absurd e2 hne
    have hpairs : ∀ p ∈ kindPairs i (P.kinds.getD i []), (pl.loc tables P p.1).val v = (pl.loc tables P p.2).val v := by
      intro p hp
      exact heq _ (gated_mem P.kinds hi' hp) (selSum_one v pl.sel i _ (List.nodup_range.filter _)
        (List.mem_filter.2 ⟨List.mem_range.2 hi', by simpa using hp⟩)
        (fun k hk hne => huniq k (List.mem_range.1 (List.mem_filter.1 hk).1) hne) hsel)
    have hsl := slotRows_sound tables P pl v (fun r hr => hand r (.inl (.inr hr)))
    have hcnt : ∀ τ, cnt τ P.kinds[i] ≤ P.nslot τ := fun τ =>
      le_maxOf (List.mem_map.2 ⟨_, List.getElem_mem hi', rfl⟩)
    have hgd : P.kinds.getD i [] = P.kinds[i] := by simp [hi']
    rw [hgd] at hpairs
    refine ⟨i, P.kinds[i], List.getElem?_eq_getElem hi', ?_⟩
    have := pairsOf_sound (pl.loc tables P) v P.kinds[i] 0 0 0
      (fun p hp => hpairs p (List.mem_cons_of_mem _ hp))
      (fun m hm => hsl.1 m (by have := hcnt 0; omega))
      (fun m hm => hsl.2.1 m (by have := hcnt 1; omega))
      (fun m hm => hsl.2.2 m (by have := hcnt 2; omega))
    exact this

theorem Place.val_c (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (w : Nat → BitVec 64) (n : Nat) :
    pl.val tables P w (.c n) = n % 2 ^ 64 := by
  simp [Place.val, Place.resolve]

theorem Place.val_f (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (w : Nat → BitVec 64) (j : Nat) :
    pl.val tables P w (.f j) = (w (pl.field + j)).toNat := by
  simp [Place.val, Place.resolve]

theorem Place.val_me (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (w : Nat → BitVec 64) :
    pl.val tables P w .me = pl.me.val w := rfl

end PanZk.ZkLean.Slab
