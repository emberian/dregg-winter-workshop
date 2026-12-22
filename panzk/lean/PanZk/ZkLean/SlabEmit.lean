/-
# PanZk.ZkLean.SlabEmit — the ZkLean circuit as a `SlabCircuit`, and its soundness

`zkLeanSlabCircuit sh` lays the three flat tables of `PanZk.ZkLean.Flat` out as `.witnessSlice`
arenas of one 64-bit word trace, compiles the local program of each table once with `SlabDsl` as
the template of a `UniformRowBlock` (instance `h` reads entry `h`'s fields and auxiliary words
and sees `h` as `Sym.me`), and pins the public prefixes (levels, expressions, public fact rows)
and the goal type handle to the public statement. The descriptor is four templates; its size does
not grow with the table capacities.

`zkLeanSlabCircuit_sat_implies_hasType`: if the public statement passes `statementOk` (a
decidable check the verifier runs on the public words: every public fact row is a constant's
type, a definition's unfolding or a synthesized recursor rule of `env`) and some trace satisfies
the circuit, then the decoded goal type is inhabited:
`∃ pf, HasType ⟨env, []⟩ [] pf (decodedGoalTy sh pubIo)`.
-/
import PanZk.ZkLean.Flat
import Dsig.Tactics.StdAxioms

namespace PanZk.ZkLean.SlabEmit

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets (sat_iff_blocks)
open PanZk.ZkLean
open PanZk.ZkLean.Slab
open PanZk.ZkLean.Flat

set_option autoImplicit false

/-- Table sizes (`2^bits` entries each) and public prefix lengths. -/
structure ZkLeanShape where
  bitsL : Nat
  bitsE : Nat
  bitsF : Nat
  pubL : Nat
  pubE : Nat
  pubF : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Fact-row reads: rows `g, p1 … p7`, four expression entries, two level entries,
a fifth expression entry. -/
def factReads : List ReadSlot :=
  (List.range 8).map (fun k => ⟨2, .f (k + 1)⟩) ++
    [⟨1, .ra 0⟩, ⟨1, .ra 1⟩, ⟨1, .ra 2⟩, ⟨1, .ra 3⟩, ⟨0, .ra 4⟩, ⟨0, .ra 5⟩, ⟨1, .ra 6⟩]

def lvlProg : Prog := ⟨[⟨0, .f 1⟩, ⟨0, .f 2⟩], 0, [], lvlKinds⟩
def exprProg : Prog := ⟨[⟨1, .f 2⟩, ⟨1, .f 3⟩, ⟨1, .f 4⟩], 1, [], exprKinds⟩
def factProg : Prog := ⟨factReads, 7, factCommon, factKinds⟩
def goalProg : Prog := ⟨factReads, 7, factCommon, goalKinds⟩

/-- Where a block template lives: fields at codes `0 .. tw`, auxiliary words at `tw .. tw + aw`,
and the entry index at code `tw + aw`. -/
def tplPlace (tw aw : Nat) : Place := ⟨0, tw, .word (tw + aw)⟩

namespace ZkLeanShape

variable (sh : ZkLeanShape)

def capL : Nat := 2 ^ sh.bitsL
def capE : Nat := 2 ^ sh.bitsE
def capF : Nat := 2 ^ sh.bitsF

def offE : Nat := sh.capL * 4
def offF : Nat := sh.offE + sh.capE * 10

def tables : List ShoutTableDecl :=
  [⟨sh.bitsL, 4, .witnessSlice 0⟩, ⟨sh.bitsE, 10, .witnessSlice sh.offE⟩,
   ⟨sh.bitsF, 17, .witnessSlice sh.offF⟩]

def awL : Nat := lvlProg.auxWidth sh.tables
def awE : Nat := exprProg.auxWidth sh.tables
def awF : Nat := max (factProg.auxWidth sh.tables) (goalProg.auxWidth sh.tables)

def auxL : Nat := sh.offF + sh.capF * 17
def auxE : Nat := sh.auxL + sh.capL * sh.awL
def auxF : Nat := sh.auxE + sh.capE * sh.awE
def numWords : Nat := sh.auxF + sh.capF * sh.awF

/-- Entries `idxBase .. idxBase + count` of a table with fields at `fieldOff + h * tw` and
auxiliary words at `auxOff + h * aw`, each checked by program `P`: one template, compiled once. -/
def entryBlock (P : Prog) (count idxBase fieldOff tw auxOff aw : Nat) : UniformRowBlock :=
  let rows := compileProg sh.tables P (tplPlace tw aw) (gated P.kinds)
  { count, idxBase
    refs := (List.range tw).map (fun j => .affine (fieldOff + idxBase * tw + j) tw) ++
      (List.range aw).map (fun k => .affine (auxOff + idxBase * aw + k) aw) ++ [.index]
    templateAndRows := rows.1
    templateShoutReads := rows.2 }

/-- Every level and expression entry, every private fact row but the last, and the last (goal)
row. Public fact rows carry no local rule (the verifier checks them). -/
def blocks : List UniformRowBlock :=
  [sh.entryBlock lvlProg sh.capL 0 0 4 sh.auxL sh.awL,
   sh.entryBlock exprProg sh.capE 0 sh.offE 10 sh.auxE sh.awE,
   sh.entryBlock factProg (sh.capF - 1 - sh.pubF) sh.pubF sh.offF 17 sh.auxF sh.awF,
   sh.entryBlock goalProg 1 (sh.capF - 1) sh.offF 17 sh.auxF sh.awF]

/-- Word index of the goal type handle (field `b` of the last fact row). -/
def goalWord : Nat := sh.offF + (sh.capF - 1) * 17 + 10

def pubIoWords : List Nat :=
  List.range (sh.pubL * 4) ++ (List.range (sh.pubE * 10)).map (sh.offE + ·) ++
    (List.range (sh.pubF * 17)).map (sh.offF + ·) ++ [sh.goalWord]

end ZkLeanShape

/-- **The ZkLean circuit**: four uniform blocks, no flat rows and no multiplications. -/
def zkLeanSlabCircuit (sh : ZkLeanShape) : SlabCircuit where
  numWords := sh.numWords
  pubIoWords := sh.pubIoWords
  andRows := []
  shoutTables := sh.tables
  blocks := sh.blocks

/-! ## The public statement -/

section Statement
variable (sh : ZkLeanShape) (pubIo : List (BitVec 64))

def pubWord (i : Nat) : Nat := (pubIo.getD i 0#64).toNat

def pubL (h j : Nat) : Nat := if h < sh.pubL then pubWord pubIo (h * 4 + j) else 0
def pubE (h j : Nat) : Nat := if h < sh.pubE then pubWord pubIo (sh.pubL * 4 + h * 10 + j) else 0
def pubF (r j : Nat) : Nat :=
  if r < sh.pubF then pubWord pubIo (sh.pubL * 4 + sh.pubE * 10 + r * 17 + j) else 0
def goalHandle : Nat := pubWord pubIo (sh.pubL * 4 + sh.pubE * 10 + sh.pubF * 17)

/-- The goal type the statement names. -/
def decodedGoalTy : Expr := denE (pubL sh pubIo) (pubE sh pubIo) (goalHandle sh pubIo)

end Statement

/-- A public fact row is a fact of `env` (decided on the public prefix). -/
def factOk (env : Env) (L E : Nat → Nat → Nat) (row : Nat → Nat) : Bool :=
  let dE := denE L E
  if row 0 = 8 then
    match dE (row 9) with
    | .const c us =>
      match env.find? c with
      | some ci =>
        us.length == ci.lparams.length && us.all (Level.paramsIn []) &&
          dE (row 10) == ci.type.instLevels ci.lparams us
      | none => false
    | _ => false
  else if row 0 = 7 then
    match dE (row 9) with
    | .const c us =>
      match env.defnVal? c with
      | some (lps, v) => us.length == lps.length && dE (row 10) == v.instLevels lps us
      | none => false
    | _ => false
  else if row 0 = 6 then
    match dE (row 9), dE (row 11) with
    | .const rn us, .const kn _ =>
      match env.recInfo? rn with
      | some (lps, ri) =>
        match List.find? (fun rr => rr.ctor == kn) ri.rules with
        | some rule =>
          us.length == lps.length &&
            row 13 == ri.nparams + ri.nmotives + ri.nminors + ri.nindices &&
            row 14 == ri.nparams + rule.nfields &&
            row 15 == ri.nparams + ri.nmotives + ri.nminors &&
            row 16 == ri.nparams &&
            dE (row 10) == rule.rhs.instLevels lps us
        | none => false
      | none => false
    | _, _ => false
  else false

/-- **The verifier's check of the public statement.** -/
def statementOk (sh : ZkLeanShape) (env : Env) (pubIo : List (BitVec 64)) : Bool :=
  decide (sh.pubF < sh.capF) && decide (sh.pubL ≤ sh.capL) && decide (sh.pubE ≤ sh.capE) &&
  (List.range sh.pubE).all (fun h => decide (pubE sh pubIo h 6 < sh.pubL) && decide (pubE sh pubIo h 7 < sh.pubL)) &&
  (List.range sh.pubF).all (fun r =>
    decide (pubF sh pubIo r 9 < sh.pubE) && decide (pubF sh pubIo r 10 < sh.pubE) &&
    decide (pubF sh pubIo r 11 < sh.pubE) && factOk env (pubL sh pubIo) (pubE sh pubIo) (pubF sh pubIo r)) &&
  decide (goalHandle sh pubIo < sh.pubE)

/-! ## Agreement of the full tables with the public prefix -/

theorem denL_congr (L L' : Nat → Nat → Nat) : ∀ l, (∀ l' ≤ l, LvlWF L l') →
    (∀ l' ≤ l, ∀ j < 4, L l' j = L' l' j) → denL L l = denL L' l := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro hwf hag
    have e := fun j (hj : j < 4) => hag l (Nat.le_refl _) j hj
    have ihc : ∀ c < l, denL L c = denL L' c := fun c hc =>
      ih c hc (fun l' hl' => hwf l' (by omega)) (fun l' hl' j hj => hag l' (by omega) j hj)
    rcases hwf l (Nat.le_refl _) with ⟨ht, _⟩ | ⟨ht, h1, _⟩ | ⟨ht, h1, h2, _⟩ | ⟨ht, h1, h2, _⟩
    · rw [denL_zero L ht, denL_zero L' (by rw [← e 0 (by decide)]; exact ht)]
    · rw [denL_succ L ht h1, denL_succ L' (by rw [← e 0 (by decide)]; exact ht)
        (by rw [← e 1 (by decide)]; exact h1), ← e 1 (by decide), ihc _ h1]
    · rw [denL_max L ht h1 h2, denL_max L' (by rw [← e 0 (by decide)]; exact ht)
        (by rw [← e 1 (by decide)]; exact h1) (by rw [← e 2 (by decide)]; exact h2),
        ← e 1 (by decide), ← e 2 (by decide), ihc _ h1, ihc _ h2]
    · rw [denL_imax L ht h1 h2, denL_imax L' (by rw [← e 0 (by decide)]; exact ht)
        (by rw [← e 1 (by decide)]; exact h1) (by rw [← e 2 (by decide)]; exact h2),
        ← e 1 (by decide), ← e 2 (by decide), ihc _ h1, ihc _ h2]

theorem denE_other (L E : Nat → Nat → Nat) {h : Nat} (ht : 10 ≤ E h 0) : denE L E h = .bvar 0 := by
  rw [denE]
  simp only [ite_f (show ¬ E h 0 = 0 by omega), ite_f (show ¬ E h 0 = 1 by omega),
    ite_f (show ¬ E h 0 = 2 by omega), ite_f (show ¬ E h 0 = 3 by omega), ite_f (show ¬ E h 0 = 4 by omega),
    ite_f (show ¬ E h 0 = 5 by omega), ite_f (show ¬ E h 0 = 6 by omega), ite_f (show ¬ E h 0 = 7 by omega),
    ite_f (show ¬ E h 0 = 8 by omega), ite_f (show ¬ E h 0 = 9 by omega)]

theorem denE_congr (L L' E E' : Nat → Nat → Nat) : ∀ h, (∀ h' ≤ h, ExprWF E h') →
    (∀ h' ≤ h, ∀ j < 8, E h' j = E' h' j) →
    (∀ h' ≤ h, denL L (E h' 6) = denL L' (E h' 6) ∧ denL L (E h' 7) = denL L' (E h' 7)) →
    denE L E h = denE L' E' h := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro hwf hag hlv
    have e := fun j (hj : j < 8) => hag h (Nat.le_refl _) j hj
    have ihc : ∀ c < h, denE L E c = denE L' E' c := fun c hc =>
      ih c hc (fun h' hh => hwf h' (by omega)) (fun h' hh j hj => hag h' (by omega) j hj)
        (fun h' hh => hlv h' (by omega))
    have w := hwf h (Nat.le_refl _)
    have t' : E' h 0 = E h 0 := (e 0 (by decide)).symm
    have c' : ∀ j, j < 8 → j ≠ 0 → E' h j = E h j := fun j hj _ => (e j hj).symm
    obtain ⟨hl6, hl7⟩ := hlv h (Nat.le_refl _)
    by_cases h0 : E h 0 = 0
    · rw [denE_bvar L E h0, denE_bvar L' E' (by rw [t']; exact h0), c' 1 (by decide) (by decide)]
    by_cases h1 : E h 0 = 1
    · rw [denE_fvar L E h1, denE_fvar L' E' (by rw [t']; exact h1), c' 1 (by decide) (by decide)]
    by_cases h2 : E h 0 = 2
    · rw [denE_sort L E h2, denE_sort L' E' (by rw [t']; exact h2), c' 6 (by decide) (by decide), hl6]
    by_cases h3 : E h 0 = 3
    · rw [denE_const L E h3, denE_const L' E' (by rw [t']; exact h3), c' 1 (by decide) (by decide),
        c' 5 (by decide) (by decide), c' 6 (by decide) (by decide), c' 7 (by decide) (by decide)]
      unfold lvls; rw [hl6, hl7]
    by_cases h8 : E h 0 = 8
    · rw [denE_lit L E h8, denE_lit L' E' (by rw [t']; exact h8), c' 1 (by decide) (by decide)]
    by_cases h4 : E h 0 = 4
    · obtain ⟨a, b⟩ := w.1 (.inl h4)
      rw [denE_app L E h4 a b, denE_app L' E' (by rw [t']; exact h4) (by rw [c' 2 (by decide) (by decide)]; exact a)
        (by rw [c' 3 (by decide) (by decide)]; exact b), c' 2 (by decide) (by decide),
        c' 3 (by decide) (by decide), ihc _ a, ihc _ b]
    by_cases h5 : E h 0 = 5
    · obtain ⟨a, b⟩ := w.1 (.inr (.inl h5))
      rw [denE_lam L E h5 a b, denE_lam L' E' (by rw [t']; exact h5) (by rw [c' 2 (by decide) (by decide)]; exact a)
        (by rw [c' 3 (by decide) (by decide)]; exact b), c' 2 (by decide) (by decide),
        c' 3 (by decide) (by decide), ihc _ a, ihc _ b]
    by_cases h6 : E h 0 = 6
    · obtain ⟨a, b⟩ := w.1 (.inr (.inr (.inl h6)))
      rw [denE_forallE L E h6 a b, denE_forallE L' E' (by rw [t']; exact h6)
        (by rw [c' 2 (by decide) (by decide)]; exact a) (by rw [c' 3 (by decide) (by decide)]; exact b),
        c' 2 (by decide) (by decide), c' 3 (by decide) (by decide), ihc _ a, ihc _ b]
    by_cases h7 : E h 0 = 7
    · obtain ⟨a, b⟩ := w.1 (.inr (.inr (.inr h7)))
      have c := w.2.1 h7
      rw [denE_letE L E h7 a b c, denE_letE L' E' (by rw [t']; exact h7)
        (by rw [c' 2 (by decide) (by decide)]; exact a) (by rw [c' 3 (by decide) (by decide)]; exact b)
        (by rw [c' 4 (by decide) (by decide)]; exact c),
        c' 2 (by decide) (by decide), c' 3 (by decide) (by decide), c' 4 (by decide) (by decide),
        ihc _ a, ihc _ b, ihc _ c]
    by_cases h9 : E h 0 = 9
    · have a := w.2.2 h9
      rw [denE_proj L E h9 a, denE_proj L' E' (by rw [t']; exact h9) (by rw [c' 2 (by decide) (by decide)]; exact a),
        c' 1 (by decide) (by decide), c' 2 (by decide) (by decide), c' 5 (by decide) (by decide), ihc _ a]
    rw [denE_other L E (by omega), denE_other L' E' (by rw [t']; omega)]

/-! ## Public fact rows -/

theorem factOk_sound' (env : Env) (tb : Tabs) (L E : Nat → Nat → Nat) (r : Nat)
    (hok : factOk env L E (tb.F r) = true)
    (hd : ∀ j, j = 9 ∨ j = 10 ∨ j = 11 → tb.dE (tb.F r j) = denE L E (tb.F r j)) :
    RowSem ⟨env, []⟩ tb r := by
  unfold factOk at hok
  have d9 := hd 9 (by omega); have d10 := hd 10 (by omega); have d11 := hd 11 (by omega)
  by_cases h8 : tb.F r 0 = 8
  · rw [ite_t h8] at hok
    rw [rowSem_axt _ tb h8, d9, d10]
    intro Γ
    split at hok
    · rename_i c us hc
      split at hok
      · rename_i ci hci
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨⟨hl, hall⟩, hty⟩ := hok
        rw [hc, hty]
        exact .const hci hl hall
      · exact absurd hok (by decide)
    · exact absurd hok (by decide)
  rw [ite_f h8] at hok
  by_cases h7 : tb.F r 0 = 7
  · rw [ite_t h7] at hok
    rw [rowSem_axc _ tb h7]
    split at hok
    · rename_i c us hc
      split at hok
      · rename_i lps v hv
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨hl, hval⟩ := hok
        exact ⟨c, us, lps, v, by rw [d9, hc], hv, hl, by rw [d10, hval]⟩
      · exact absurd hok (by decide)
    · exact absurd hok (by decide)
  rw [ite_f h7] at hok
  by_cases h6 : tb.F r 0 = 6
  · rw [ite_t h6] at hok
    rw [rowSem_schema _ tb h6]
    split at hok
    · rename_i rn us kn cus hr hk
      split at hok
      · rename_i lps ri hri
        split at hok
        · rename_i rule hrule
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          obtain ⟨⟨⟨⟨⟨hl, h13⟩, h14⟩, h15⟩, h16⟩, hrhs⟩ := hok
          exact ⟨rn, kn, us, cus, lps, ri, rule, by rw [d9, hr], by rw [d11, hk], hri, hrule, hl, h13, h14,
            h15, h16, by rw [d10, hrhs]⟩
        · exact absurd hok (by decide)
      · exact absurd hok (by decide)
    · exact absurd hok (by decide)
  rw [ite_f h6] at hok
  exact absurd hok (by decide)

theorem factOk_congr (env : Env) (L E : Nat → Nat → Nat) (row row' : Nat → Nat)
    (h : ∀ j < 17, row j = row' j) : factOk env L E row = factOk env L E row' := by
  unfold factOk
  rw [h 0 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide), h 13 (by decide),
    h 14 (by decide), h 15 (by decide), h 16 (by decide)]

theorem factOk_sound (env : Env) (tb : Tabs) (L E : Nat → Nat → Nat) (r : Nat) (row : Nat → Nat)
    (hok : factOk env L E row = true) (hrow : ∀ j < 17, tb.F r j = row j)
    (hd : ∀ j, j = 9 ∨ j = 10 ∨ j = 11 → tb.dE (tb.F r j) = denE L E (tb.F r j)) :
    RowSem ⟨env, []⟩ tb r :=
  factOk_sound' env tb L E r (by rw [factOk_congr env L E _ _ hrow]; exact hok) hd

/-! ## From a satisfying trace to the flat tables -/

section Bridge
variable (sh : ZkLeanShape) (w : Nat → BitVec 64)

def tabsOf : Tabs :=
  ⟨fun h j => (w (h * 4 + j)).toNat, fun h j => (w (sh.offE + h * 10 + j)).toNat,
   fun h j => (w (sh.offF + h * 17 + j)).toNat⟩

theorem view_field (P : Prog) (count idxBase fieldOff tw auxOff aw r j : Nat) (hj : j < tw) :
    (sh.entryBlock P count idxBase fieldOff tw auxOff aw).view r w j =
      w (fieldOff + (idxBase + r) * tw + j) := by
  have hj' : j < ((List.range tw).map (fun j => BlockRef.affine (fieldOff + idxBase * tw + j) tw)).length := by
    simpa using hj
  simp only [UniformRowBlock.view, ZkLeanShape.entryBlock, List.append_assoc,
    List.getElem?_append_left hj', List.getElem?_map, List.getElem?_range hj, Option.map_some,
    BlockRef.value]
  congr 1
  rw [Nat.add_mul]
  omega

theorem view_index (P : Prog) (count idxBase fieldOff tw auxOff aw r : Nat) :
    (sh.entryBlock P count idxBase fieldOff tw auxOff aw).view r w (tw + aw) =
      BitVec.ofNat 64 (idxBase + r) := by
  simp [UniformRowBlock.view, ZkLeanShape.entryBlock, BlockRef.value]

/-- What a satisfied entry block says about instance `r`, read through the template place. -/
theorem entryBlock_sound (P : Prog) (count idxBase fieldOff tw auxOff aw : Nat)
    (hn : P.kinds.length < 2 ^ 64)
    (hb : (sh.entryBlock P count idxBase fieldOff tw auxOff aw).Sat sh.tables w) (r : Nat) (hr : r < count) :
    ∃ v : Nat → BitVec 64,
      (∀ k (s : ReadSlot), P.reads[k]? = some s → ReadOk sh.tables P (tplPlace tw aw) v w k s) ∧
      (∀ a ∈ P.common, a.holds ((tplPlace tw aw).val sh.tables P v)) ∧
      (∃ (i : Nat) (atoms : List Atom), P.kinds[i]? = some atoms ∧
        ∀ a ∈ atoms, a.holds ((tplPlace tw aw).val sh.tables P v)) ∧
      (∀ j < tw, (tplPlace tw aw).val sh.tables P v (.f j) = (w (fieldOff + (idxBase + r) * tw + j)).toNat) ∧
      (tplPlace tw aw).val sh.tables P v .me = (idxBase + r) % 2 ^ 64 := by
  obtain ⟨ha, hrd⟩ := hb r hr
  obtain ⟨hreads, hcm, hk⟩ := compileProg_sound sh.tables P (tplPlace tw aw) _ w _ rfl hn ha hrd
  refine ⟨_, hreads, hcm, hk, fun j hj => ?_, ?_⟩
  · rw [Place.val_f, show (tplPlace tw aw).field = 0 from rfl, Nat.zero_add, view_field sh w P _ _ _ _ _ _ _ _ hj]
  · rw [Place.val_me, show (tplPlace tw aw).me = .word (tw + aw) from rfl, Op.val_word, view_index,
      BitVec.toNat_ofNat]

theorem blocks_sat {b : UniformRowBlock} (hb : ∀ b ∈ sh.blocks, b.Sat sh.tables w)
    (hm : b ∈ sh.blocks) : b.Sat sh.tables w := hb b hm

theorem tables_get0 : sh.tables[0]? = some ⟨sh.bitsL, 4, .witnessSlice 0⟩ := rfl
theorem tables_get1 : sh.tables[1]? = some ⟨sh.bitsE, 10, .witnessSlice sh.offE⟩ := rfl
theorem tables_get2 : sh.tables[2]? = some ⟨sh.bitsF, 17, .witnessSlice sh.offF⟩ := rfl

/-- A satisfied read of table `t` returns the addressed tuple of the flat tables. -/
theorem read_tab {P : Prog} {pl : Place} {v : Nat → BitVec 64} {k : Nat} {s : ReadSlot}
    (hok : ReadOk sh.tables P pl v w k s) :
    (s.table = 0 → pl.val sh.tables P v s.addr < sh.capL ∧
      ∀ j < 4, pl.val sh.tables P v (.rd k j) = (tabsOf sh w).L (pl.val sh.tables P v s.addr) j) ∧
    (s.table = 1 → pl.val sh.tables P v s.addr < sh.capE ∧
      ∀ j < 10, pl.val sh.tables P v (.rd k j) = (tabsOf sh w).E (pl.val sh.tables P v s.addr) j) ∧
    (s.table = 2 → pl.val sh.tables P v s.addr < sh.capF ∧
      ∀ j < 17, pl.val sh.tables P v (.rd k j) = (tabsOf sh w).F (pl.val sh.tables P v s.addr) j) := by
  obtain ⟨decl, hd, ha, hv⟩ := hok
  refine ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
  · rw [ht, tables_get0] at hd; cases hd
    refine ⟨ha, fun j hj => ?_⟩
    rw [hv j hj]; simp [ShoutTableDecl.entryWord, tabsOf]
  · rw [ht, tables_get1] at hd; cases hd
    exact ⟨ha, fun j hj => by rw [hv j hj]; rfl⟩
  · rw [ht, tables_get2] at hd; cases hd
    exact ⟨ha, fun j hj => by rw [hv j hj]; rfl⟩

theorem lvl_wf (hb : ∀ b ∈ sh.blocks, b.Sat sh.tables w) :
    ∀ h < sh.capL, LvlWF (tabsOf sh w).L h := by
  intro h hh
  obtain ⟨v, hreads, -, ⟨i, atoms, hi, hk⟩, hf, hme⟩ := entryBlock_sound sh w lvlProg sh.capL 0 0 4 sh.auxL sh.awL
    (by simp [lvlProg, lvlKinds]) (hb _ (by simp [ZkLeanShape.blocks])) h hh
  have r0 := (read_tab sh w (hreads 0 _ rfl)).1 rfl
  have r1 := (read_tab sh w (hreads 1 _ rfl)).1 rfl
  have hf' : ∀ j, j < 4 → (tplPlace 4 sh.awL).val sh.tables lvlProg v (.f j) = (tabsOf sh w).L h j :=
    fun j hj => by rw [hf j hj]; simp [tabsOf]
  apply lvlKinds_sound _ h _ hf' (Place.val_c _ _ _ v) (by rw [hme, Nat.zero_add])
    (fun j hj => by rw [r0.2 j hj, hf' 1 (by decide)])
    (fun j hj => by rw [r1.2 j hj, hf' 2 (by decide)]) atoms (List.mem_of_getElem? hi) hk

theorem expr_local (hb : ∀ b ∈ sh.blocks, b.Sat sh.tables w) :
    ∀ h < sh.capE, ExprWF (tabsOf sh w).E h ∧ ExprRangeLocal (tabsOf sh w).E h := by
  intro h hh
  obtain ⟨v, hreads, -, ⟨i, atoms, hi, hk⟩, hf, hme⟩ := entryBlock_sound sh w exprProg sh.capE 0 sh.offE 10 sh.auxE sh.awE
    (by simp [exprProg, exprKinds]) (hb _ (by simp [ZkLeanShape.blocks])) h hh
  have hf' : ∀ j, j < 10 → (tplPlace 10 sh.awE).val sh.tables exprProg v (.f j) = (tabsOf sh w).E h j :=
    fun j hj => by rw [hf j hj]; simp [tabsOf]
  have r0 := (read_tab sh w (hreads 0 _ rfl)).2.1 rfl
  have r1 := (read_tab sh w (hreads 1 _ rfl)).2.1 rfl
  have r2 := (read_tab sh w (hreads 2 _ rfl)).2.1 rfl
  exact exprKinds_sound _ h _ hf' (Place.val_c _ _ _ v) (by rw [hme, Nat.zero_add])
    (fun j hj => by rw [r0.2 j hj, hf' 2 (by decide)])
    (fun j hj => by rw [r1.2 j hj, hf' 3 (by decide)])
    (fun j hj => by rw [r2.2 j hj, hf' 4 (by decide)]) atoms (List.mem_of_getElem? hi) hk

theorem expr_wf (hb : ∀ b ∈ sh.blocks, b.Sat sh.tables w) :
    ∀ h < sh.capE, ExprWF (tabsOf sh w).E h := fun h hh => (expr_local sh w hb h hh).1

theorem expr_range (hb : ∀ b ∈ sh.blocks, b.Sat sh.tables w) :
    ∀ h < sh.capE, RangeWF (tabsOf sh w).L (tabsOf sh w).E h :=
  rangeWF_of_local _ _ _ (expr_wf sh w hb) (fun h hh => (expr_local sh w hb h hh).2)

theorem factReads_get (k : Nat) (hk : k < 8) : factReads[k]? = some ⟨2, .f (k + 1)⟩ := by
  unfold factReads
  rw [List.getElem?_append_left (by simpa using hk)]
  simp [hk]

/-- The view of a fact row `r` checked by a program with the fact reads. -/
theorem fview_of {P : Prog} (hPr : P.reads = factReads) {pl : Place} {v : Nat → BitVec 64} {r : Nat}
    (hreads : ∀ k (s : ReadSlot), P.reads[k]? = some s → ReadOk sh.tables P pl v w k s)
    (hf : ∀ j < 17, pl.val sh.tables P v (.f j) = (tabsOf sh w).F r j)
    (hme : pl.val sh.tables P v .me = r % 2 ^ 64) :
    FView (tabsOf sh w) sh.capL sh.capE r (pl.val sh.tables P v) := by
  have rd := fun (k : Nat) (s : ReadSlot) (h : P.reads[k]? = some s) => read_tab sh w (hreads k s h)
  have hE := fun (k : Nat) (hk : k < 4) =>
    (rd (8 + k) ⟨1, .ra k⟩ (by
      rw [hPr]; simp only [factReads]
      rw [List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega)]
      simp only [List.length_map, List.length_range]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl)).2.1 rfl
  have hL := fun (k : Nat) (hk : k < 2) =>
    (rd (12 + k) ⟨0, .ra (4 + k)⟩ (by
      rw [hPr]; simp only [factReads]
      rw [List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega)]
      simp only [List.length_map, List.length_range]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl)).1 rfl
  have hE4 := (rd 14 ⟨1, .ra 6⟩ (by rw [hPr]; rfl)).2.1 rfl
  refine ⟨hf, Place.val_c _ _ _ v, hme, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k j hk hj
    have := (rd k ⟨2, .f (k + 1)⟩ (by rw [hPr]; exact factReads_get k hk)).2.2 rfl
    rw [this.2 j hj, hf (k + 1) (by omega)]
  · exact (hE 0 (by decide)).2
  · exact (hE 1 (by decide)).2
  · exact (hE 2 (by decide)).2
  · exact (hE 3 (by decide)).2
  · exact hE4.2
  · exact (hE 0 (by decide)).1
  · exact (hE 1 (by decide)).1
  · exact (hE 2 (by decide)).1
  · exact (hE 3 (by decide)).1
  · exact hE4.1
  · exact (hL 0 (by decide)).2
  · exact (hL 1 (by decide)).2
  · exact (hL 0 (by decide)).1
  · exact (hL 1 (by decide)).1

theorem fact_view (hb : ∀ b ∈ sh.blocks, b.Sat sh.tables w) (r : Nat) (hq : sh.pubF ≤ r) (hr : r < sh.capF) :
    ∃ ρ, FView (tabsOf sh w) sh.capL sh.capE r ρ ∧ (∀ a ∈ factCommon, a.holds ρ) ∧
      ∃ atoms ∈ (if r + 1 = sh.capF then goalKinds else factKinds), ∀ a ∈ atoms, a.holds ρ := by
  by_cases hlast : r + 1 = sh.capF
  · obtain ⟨v, hreads, hcm, ⟨i, atoms, hi, hk⟩, hf, hme⟩ :=
      entryBlock_sound sh w goalProg 1 (sh.capF - 1) sh.offF 17 sh.auxF sh.awF
        (by simp [goalProg, goalKinds]) (hb _ (by simp [ZkLeanShape.blocks])) 0 (by decide)
    have e : sh.capF - 1 + 0 = r := by omega
    rw [e] at hf hme
    refine ⟨_, fview_of sh w rfl hreads (fun j hj => by rw [hf j hj]; rfl) hme, hcm, atoms, ?_, hk⟩
    rw [ite_t hlast]; exact List.mem_of_getElem? hi
  · obtain ⟨v, hreads, hcm, ⟨i, atoms, hi, hk⟩, hf, hme⟩ :=
      entryBlock_sound sh w factProg (sh.capF - 1 - sh.pubF) sh.pubF sh.offF 17 sh.auxF sh.awF
        (by simp [factProg, factKinds]) (hb _ (by simp [ZkLeanShape.blocks])) (r - sh.pubF) (by omega)
    have e : sh.pubF + (r - sh.pubF) = r := by omega
    rw [e] at hf hme
    refine ⟨_, fview_of sh w rfl hreads (fun j hj => by rw [hf j hj]; rfl) hme, hcm, atoms, ?_, hk⟩
    rw [ite_f hlast]; exact List.mem_of_getElem? hi

end Bridge

/-! ## Public words -/

section Pins
variable (sh : ZkLeanShape) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)

theorem pin (hlen : pubIo.length = sh.pubIoWords.length)
    (hpin : ∀ (k : Nat) (hk : k < pubIo.length) (hkw : k < sh.pubIoWords.length),
      w (sh.pubIoWords[k]'hkw) = pubIo[k]'hk)
    (k i : Nat) (hki : sh.pubIoWords[k]? = some i) : (w i).toNat = pubWord pubIo k := by
  obtain ⟨hkw, he⟩ := List.getElem?_eq_some_iff.1 hki
  have hk : k < pubIo.length := hlen ▸ hkw
  rw [← he, hpin k hk hkw, pubWord, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

theorem seg1 (h j : Nat) (hh : h < sh.pubL) (hj : j < 4) : sh.pubIoWords[h * 4 + j]? = some (h * 4 + j) := by
  have hi : h * 4 + j < sh.pubL * 4 := by omega
  unfold ZkLeanShape.pubIoWords
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
    List.getElem?_append_left (by simp; omega)]
  simp [hi]

theorem seg2 (h j : Nat) (hh : h < sh.pubE) (hj : j < 10) :
    sh.pubIoWords[sh.pubL * 4 + (h * 10 + j)]? = some (sh.offE + (h * 10 + j)) := by
  have hi : h * 10 + j < sh.pubE * 10 := by omega
  unfold ZkLeanShape.pubIoWords
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
    List.getElem?_append_right (by simp)]
  simp [hi]

theorem seg3 (r j : Nat) (hr : r < sh.pubF) (hj : j < 17) :
    sh.pubIoWords[sh.pubL * 4 + sh.pubE * 10 + (r * 17 + j)]? = some (sh.offF + (r * 17 + j)) := by
  have hi : r * 17 + j < sh.pubF * 17 := by omega
  unfold ZkLeanShape.pubIoWords
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
  simp [hi]

theorem seg4 : sh.pubIoWords[sh.pubL * 4 + sh.pubE * 10 + sh.pubF * 17]? = some sh.goalWord := by
  unfold ZkLeanShape.pubIoWords
  rw [List.getElem?_append_right (by simp; omega)]
  simp [Nat.add_assoc]

end Pins

/-! ## Soundness -/

/-- **ZkLean soundness.** If the verifier's check of the public statement passes and some word
trace satisfies the circuit, the decoded goal type has a closed inhabitant in `env`. -/
theorem zkLeanSlabCircuit_sat_implies_hasType (sh : ZkLeanShape) (env : Env) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hok : statementOk sh env pubIo = true)
    (hSat : (zkLeanSlabCircuit sh).Sat pubIo w) :
    ∃ pf, HasType ⟨env, []⟩ [] pf (decodedGoalTy sh pubIo) := by
  obtain ⟨-, hp, -⟩ := (sat_iff_blocks _ pubIo w).1 hSat
  obtain ⟨hlen, hpin, -⟩ := hSat
  simp only [statementOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨hqF, hqL⟩, hqE⟩, hclo⟩, hfacts⟩, hgoal⟩ := hok
  let tb := tabsOf sh w
  have hLwf := lvl_wf sh w hp
  have hEwf := expr_wf sh w hp
  have hRwf := expr_range sh w hp
  have pn := pin sh pubIo w hlen hpin
  have agL : ∀ h < sh.pubL, ∀ j < 4, tb.L h j = pubL sh pubIo h j := fun h hh j hj => by
    unfold pubL; rw [ite_t hh]; exact pn _ _ (seg1 sh h j hh hj)
  have agE : ∀ h < sh.pubE, ∀ j < 8, tb.E h j = pubE sh pubIo h j := fun h hh j hj => by
    unfold pubE; rw [ite_t hh, show sh.pubL * 4 + h * 10 + j = sh.pubL * 4 + (h * 10 + j) by omega]
    have := pn _ _ (seg2 sh h j hh (by omega))
    rw [← this]; show (w (sh.offE + h * 10 + j)).toNat = _; rw [Nat.add_assoc]
  have agF : ∀ r < sh.pubF, ∀ j < 17, tb.F r j = pubF sh pubIo r j := fun r hr j hj => by
    unfold pubF; rw [ite_t hr, show sh.pubL * 4 + sh.pubE * 10 + r * 17 + j =
      sh.pubL * 4 + sh.pubE * 10 + (r * 17 + j) by omega]
    have := pn _ _ (seg3 sh r j hr hj)
    rw [← this]; show (w (sh.offF + r * 17 + j)).toNat = _; rw [Nat.add_assoc]
  have dL : ∀ l < sh.pubL, denL tb.L l = denL (pubL sh pubIo) l := fun l hl =>
    denL_congr _ _ l (fun l' hl' => hLwf l' (by omega)) (fun l' hl' j hj => agL l' (by omega) j hj)
  have dE : ∀ h < sh.pubE, denE tb.L tb.E h = denE (pubL sh pubIo) (pubE sh pubIo) h := fun h hh =>
    denE_congr _ _ _ _ h (fun h' hh' => hEwf h' (by omega)) (fun h' hh' j hj => agE h' (by omega) j hj)
      (fun h' hh' => by
        have c := hclo h' (by omega)
        rw [agE h' (by omega) 6 (by decide), agE h' (by omega) 7 (by decide)]
        exact ⟨dL _ c.1, dL _ c.2⟩)
  have hpub : ∀ r < sh.pubF, RowSem ⟨env, []⟩ tb r := fun r hr => by
    obtain ⟨⟨⟨h9, h10⟩, h11⟩, hf⟩ := hfacts r hr
    refine factOk_sound env tb _ _ r _ hf (agF r hr) (fun j hj => ?_)
    rw [agF r hr j (by omega)]
    rcases hj with rfl | rfl | rfl
    · exact dE _ h9
    · exact dE _ h10
    · exact dE _ h11
  have hcap : 0 < sh.capF := Nat.two_pow_pos _
  have hall := flat_sound ⟨env, []⟩ tb sh.capL sh.capE sh.capF sh.pubF hLwf hEwf hRwf hpub
    (fact_view sh w hp)
  have hlast : sh.capF - 1 < sh.capF := by omega
  have hrow := hall _ hlast
  obtain ⟨ρ, fv, _, atoms, hmem, hk⟩ := fact_view sh w hp _ (by omega) hlast
  rw [ite_t (by omega)] at hmem
  simp only [goalKinds, List.mem_singleton] at hmem
  subst hmem
  have hc := hk (isCls 9) (by simp [kGoal])
  simp only [isCls, Atom.holds, fv.f 0 (by decide), fv.c] at hc
  rw [rowSem_goal _ tb hc] at hrow
  have hg : tb.F (sh.capF - 1) 10 = goalHandle sh pubIo := pn _ _ (seg4 sh)
  rw [hg] at hrow
  refine ⟨tb.dE (tb.F (sh.capF - 1) 9), ?_⟩
  unfold decodedGoalTy
  rw [← dE _ hgoal]
  exact hrow

#assert_std_axioms zkLeanSlabCircuit_sat_implies_hasType

end PanZk.ZkLean.SlabEmit
