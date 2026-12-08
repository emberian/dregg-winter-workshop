import PanZk.HolMeta.EndToEnd
import PanZk.HolMeta.LinkCheck
import PanZk.HolMeta.TypeDef
import PanZk.OpenTheory.Tooth

/-!
# Lean 4 → OpenTheory export of `Word64` / `Bool` equational laws

A first-order equational law over `BitVec 64` and `Bool` is written as a deep
embedding (`WTerm`, `BTerm`, `EqLaw`) whose denotation is ordinary Lean
(`EqLaw.Valid`). `emitEqArticle` writes it as an OpenTheory article over the
HOL4 `words` constants, and `emitEqArticle_checks_sound` says what the
OpenTheory kernel's acceptance of that article means.

The article states the law with the `axiom` command, so the exported theorem
`⊢ lhs = rhs` records the law as its one article assumption. Nothing is
derived inside the HOL kernel. The Lean proof of `EqLaw.Valid` is what makes
the assumption true: in every standard model that reads `word64` as
`BitVec 64` (`Word64Rep`), the recorded assumption holds, and
`checkText_sat` then gives the exported sequent.

This is an assumption article, not a way to admit a law: the kernel accepts the article of a
false law as readily (`#guard acceptsExactly add_absorb_bad`), and all that stands between that
article and a false conclusion is the hypothesis `EqLaw.Valid` of the soundness theorem.
`checkTextStrict` is the importer that admits laws: it refuses every article whose exported
theorems record an assumption, so it refuses every article `emitEqArticle` writes
(`emitEqArticle_strict_rejected`), and what it accepts with no definitions holds in every model
(`checkTextStrict_sound`). Laws that hold with no assumption are exported as primitive-rule
derivations by `PanZk.Bushel.HolDerivExport`.

`checkText` cannot be evaluated by the Lean kernel (its stores are hash maps
keyed on strings), so acceptance of a given article is a hypothesis of the
theorem, and is checked for the example laws by `#guard`. `exportsLaw` is the
decidable check that an exported theorem is the one the law translates to.
-/

namespace PanZk.Bushel.HolExport

open PanZk.OpenTheory PanZk.HolMeta

set_option autoImplicit false

/-! ## Laws and their Lean denotation -/

/-- A `Word64` term. `var i` is the free variable `x<i>`. -/
inductive WTerm where
  | var (i : Nat)
  | lit (w : BitVec 64)
  | and (a b : WTerm)
  | or (a b : WTerm)
  | xor (a b : WTerm)
  | add (a b : WTerm)
  | sub (a b : WTerm)
  | not (a : WTerm)
  deriving Repr

def WTerm.eval (env : Nat → BitVec 64) : WTerm → BitVec 64
  | .var i => env i
  | .lit w => w
  | .and a b => a.eval env &&& b.eval env
  | .or a b => a.eval env ||| b.eval env
  | .xor a b => a.eval env ^^^ b.eval env
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .not a => ~~~ a.eval env

/-- A boolean term over `Word64` atoms. `wlo` is unsigned `<`. -/
inductive BTerm where
  | tt
  | ff
  | not (a : BTerm)
  | and (a b : BTerm)
  | or (a b : BTerm)
  | weq (a b : WTerm)
  | wlo (a b : WTerm)
  deriving Repr

/-- The value is a `Bool`, so a law can be run on a valuation. The HOL reading
of a `bool`-typed term is the proposition `eval = true` (`den_bHol`). -/
def BTerm.eval (env : Nat → BitVec 64) : BTerm → Bool
  | .tt => true
  | .ff => false
  | .not a => !a.eval env
  | .and a b => a.eval env && b.eval env
  | .or a b => a.eval env || b.eval env
  | .weq a b => decide (a.eval env = b.eval env)
  | .wlo a b => decide (a.eval env < b.eval env)

inductive EqLaw where
  | word (lhs rhs : WTerm)
  | bool (lhs rhs : BTerm)
  deriving Repr

def EqLaw.HoldsAt (env : Nat → BitVec 64) : EqLaw → Prop
  | .word l r => l.eval env = r.eval env
  | .bool l r => l.eval env = r.eval env

/-- The law holds at every valuation of its variables. -/
def EqLaw.Valid (law : EqLaw) : Prop := ∀ env, law.HoldsAt env

/-! ## HOL types and constants -/

def nOne : OTName := ⟨["HOL4", "one", "one"]⟩
def nBit0Ty : OTName := ⟨["HOL4", "fcp", "bit0"]⟩
def nCart : OTName := ⟨["HOL4", "fcp", "cart"]⟩
def nNum : OTName := ⟨["HOL4", "num", "num"]⟩

/-- The HOL types the translation uses. -/
inductive STy where
  | bool
  | arr (a b : STy)
  | one
  | num
  | bit0 (a : STy)
  | cart (a b : STy)
  deriving Repr

def STy.hol : STy → HolType
  | .bool => boolAt 0
  | .arr a b => arrowAt 0 a.hol b.hol
  | .one => .mk 0 (.op nOne .undef [])
  | .num => .mk 0 (.op nNum .undef [])
  | .bit0 a => .mk 0 (.op nBit0Ty .undef [a.hol])
  | .cart a b => .mk 0 (.op nCart .undef [a.hol, b.hol])

/-- `:bool[64]`, HOL4's `word64`: `cart bool (bit0 (bit0 (bit0 (bit0 (bit0 (bit0 one))))))`. -/
abbrev STy.w64 : STy := .cart .bool (.bit0 (.bit0 (.bit0 (.bit0 (.bit0 (.bit0 .one))))))

abbrev wUnTy : STy := .arr .w64 .w64
abbrev wBinTy : STy := .arr .w64 (.arr .w64 .w64)
abbrev wRelTy : STy := .arr .w64 (.arr .w64 .bool)
abbrev bUnTy : STy := .arr .bool .bool
abbrev bBinTy : STy := .arr .bool (.arr .bool .bool)
abbrev numUnTy : STy := .arr .num .num
abbrev n2wTy : STy := .arr .num .w64
abbrev eqTy (s : STy) : STy := .arr s (.arr s .bool)

def nWAnd : OTName := ⟨["HOL4", "words", "word_and"]⟩
def nWOr : OTName := ⟨["HOL4", "words", "word_or"]⟩
def nWXor : OTName := ⟨["HOL4", "words", "word_xor"]⟩
def nWAdd : OTName := ⟨["HOL4", "words", "word_add"]⟩
def nWSub : OTName := ⟨["HOL4", "words", "word_sub"]⟩
def nWNot : OTName := ⟨["HOL4", "words", "word_1comp"]⟩
def nWLo : OTName := ⟨["HOL4", "words", "word_lo"]⟩
def nN2w : OTName := ⟨["HOL4", "words", "n2w"]⟩
def nZero : OTName := ⟨["HOL4", "num", "0"]⟩
def nNumeral : OTName := ⟨["HOL4", "arithmetic", "NUMERAL"]⟩
def nArithZero : OTName := ⟨["HOL4", "arithmetic", "ZERO"]⟩
def nBit1 : OTName := ⟨["HOL4", "arithmetic", "BIT1"]⟩
def nBit2 : OTName := ⟨["HOL4", "arithmetic", "BIT2"]⟩
def nT : OTName := ⟨["HOL4", "bool", "T"]⟩
def nF : OTName := ⟨["HOL4", "bool", "F"]⟩
def nNot : OTName := ⟨["HOL4", "bool", "~"]⟩
def nAnd : OTName := ⟨["HOL4", "bool", "/\\"]⟩
def nOr : OTName := ⟨["HOL4", "bool", "\\/"]⟩

/-- The variable `x<i>`. -/
def xName (i : Nat) : OTName := ⟨["x" ++ toString i]⟩

/-! ## Typed terms -/

/-- A closed-context term with its typing derivation. Identifiers are zero. -/
structure TTerm (s : STy) where
  tm : Term
  wt : Wt [] tm s.hol

def tCn (n : OTName) (s : STy) : TTerm s :=
  ⟨.mk 0 (.const n .undef s.hol), .const [] n .undef s.hol 0⟩

def tFv (n : OTName) (s : STy) : TTerm s :=
  ⟨.mk 0 (.fvar n s.hol), .fvar [] n s.hol 0⟩

def tAp {a b : STy} (f : TTerm (.arr a b)) (x : TTerm a) : TTerm b :=
  ⟨.mk 0 (.app f.tm x.tm b.hol), .app [] f.tm x.tm a.hol b.hol 0 0 f.wt x.wt⟩

def tEq {s : STy} (l r : TTerm s) : TTerm .bool :=
  tAp (tAp (tCn eqName (eqTy s)) l) r

/-- The binary digits of a HOL4 numeral: `ZERO`, `BIT1 n = 2n+1`, `BIT2 n = 2n+2`. -/
def bitsTm : Nat → TTerm .num
  | 0 => tCn nArithZero .num
  | n + 1 =>
    if n % 2 = 0 then tAp (tCn nBit1 numUnTy) (bitsTm (n / 2))
    else tAp (tCn nBit2 numUnTy) (bitsTm (n / 2))
decreasing_by all_goals omega

/-- A HOL4 numeral: the constant `0`, or `NUMERAL` applied to the digits. -/
def numTm (n : Nat) : TTerm .num :=
  if n = 0 then tCn nZero .num else tAp (tCn nNumeral numUnTy) (bitsTm n)

def wBin (n : OTName) (a b : TTerm .w64) : TTerm .w64 :=
  tAp (tAp (tCn n wBinTy) a) b

def bBin (n : OTName) (a b : TTerm .bool) : TTerm .bool :=
  tAp (tAp (tCn n bBinTy) a) b

/-- The HOL term of a `Word64` term. -/
def wHol : WTerm → TTerm .w64
  | .var i => tFv (xName i) .w64
  | .lit w => tAp (tCn nN2w n2wTy) (numTm w.toNat)
  | .and a b => wBin nWAnd (wHol a) (wHol b)
  | .or a b => wBin nWOr (wHol a) (wHol b)
  | .xor a b => wBin nWXor (wHol a) (wHol b)
  | .add a b => wBin nWAdd (wHol a) (wHol b)
  | .sub a b => wBin nWSub (wHol a) (wHol b)
  | .not a => tAp (tCn nWNot wUnTy) (wHol a)

/-- The HOL term of a boolean term. -/
def bHol : BTerm → TTerm .bool
  | .tt => tCn nT .bool
  | .ff => tCn nF .bool
  | .not a => tAp (tCn nNot bUnTy) (bHol a)
  | .and a b => bBin nAnd (bHol a) (bHol b)
  | .or a b => bBin nOr (bHol a) (bHol b)
  | .weq a b => tEq (wHol a) (wHol b)
  | .wlo a b => tAp (tAp (tCn nWLo wRelTy) (wHol a)) (wHol b)

/-- The HOL term `lhs = rhs` of a law, at `word64` or at `bool`. -/
def lawTm : EqLaw → TTerm .bool
  | .word l r => tEq (wHol l) (wHol r)
  | .bool l r => tEq (bHol l) (bHol r)

/-! ## The article -/

def escChar (c : Char) : String :=
  if c == '\\' then "\\\\"
  else if c == '"' then "\\\""
  else if c == '.' then "\\."
  else if c == '\n' then "\\n"
  else String.singleton c

/-- An article name token: components joined by `.`, special characters escaped. -/
def quoteName (n : OTName) : String :=
  "\"" ++ ".".intercalate (n.comps.map fun s => String.join (s.toList.map escChar)) ++ "\""

def STy.emit : STy → List String
  | .bool => [quoteName boolName, "typeOp", "nil", "opType"]
  | .arr a b =>
    [quoteName arrowName, "typeOp"] ++ a.emit ++ b.emit ++ ["nil", "cons", "cons", "opType"]
  | .one => [quoteName nOne, "typeOp", "nil", "opType"]
  | .num => [quoteName nNum, "typeOp", "nil", "opType"]
  | .bit0 a => [quoteName nBit0Ty, "typeOp"] ++ a.emit ++ ["nil", "cons", "opType"]
  | .cart a b =>
    [quoteName nCart, "typeOp"] ++ a.emit ++ b.emit ++ ["nil", "cons", "cons", "opType"]

def eCn (n : OTName) (s : STy) : List String :=
  [quoteName n, "const"] ++ s.emit ++ ["constTerm"]

def eFv (n : OTName) (s : STy) : List String :=
  [quoteName n] ++ s.emit ++ ["var", "varTerm"]

def eAp (f x : List String) : List String := f ++ x ++ ["appTerm"]

def eEq (s : STy) (l r : List String) : List String :=
  eAp (eAp (eCn eqName (eqTy s)) l) r

def bitsEmit : Nat → List String
  | 0 => eCn nArithZero .num
  | n + 1 =>
    if n % 2 = 0 then eAp (eCn nBit1 numUnTy) (bitsEmit (n / 2))
    else eAp (eCn nBit2 numUnTy) (bitsEmit (n / 2))
decreasing_by all_goals omega

def numEmit (n : Nat) : List String :=
  if n = 0 then eCn nZero .num else eAp (eCn nNumeral numUnTy) (bitsEmit n)

def wEmit : WTerm → List String
  | .var i => eFv (xName i) .w64
  | .lit w => eAp (eCn nN2w n2wTy) (numEmit w.toNat)
  | .and a b => eAp (eAp (eCn nWAnd wBinTy) (wEmit a)) (wEmit b)
  | .or a b => eAp (eAp (eCn nWOr wBinTy) (wEmit a)) (wEmit b)
  | .xor a b => eAp (eAp (eCn nWXor wBinTy) (wEmit a)) (wEmit b)
  | .add a b => eAp (eAp (eCn nWAdd wBinTy) (wEmit a)) (wEmit b)
  | .sub a b => eAp (eAp (eCn nWSub wBinTy) (wEmit a)) (wEmit b)
  | .not a => eAp (eCn nWNot wUnTy) (wEmit a)

def bEmit : BTerm → List String
  | .tt => eCn nT .bool
  | .ff => eCn nF .bool
  | .not a => eAp (eCn nNot bUnTy) (bEmit a)
  | .and a b => eAp (eAp (eCn nAnd bBinTy) (bEmit a)) (bEmit b)
  | .or a b => eAp (eAp (eCn nOr bBinTy) (bEmit a)) (bEmit b)
  | .weq a b => eEq .w64 (wEmit a) (wEmit b)
  | .wlo a b => eAp (eAp (eCn nWLo wRelTy) (wEmit a)) (wEmit b)

def lawEmit : EqLaw → List String
  | .word l r => eEq .w64 (wEmit l) (wEmit r)
  | .bool l r => eEq .bool (bEmit l) (bEmit r)

/-- The commands around a term `c`: `axiom` on `c` with no hypotheses, then
`thm` exporting `⊢ c`. The term is kept in dictionary slot 0 in between. -/
def articleOf (body : List String) : String :=
  "\n".intercalate
    (["6", "version", "nil"] ++ body ++ ["0", "def", "axiom", "nil", "0", "remove", "thm"]) ++ "\n"

/-- The OpenTheory article of a law. It builds the term `lhs = rhs`, runs
`axiom` on it with no hypotheses and exports the result with `thm`. The
exported theorem `⊢ lhs = rhs` therefore records the law itself as its single
article assumption (`Thm.axioms`): it is a Lean-certified article assumption,
not a derivation by the HOL kernel. What discharges the assumption is the Lean
proof of `EqLaw.Valid` (`emitEqArticle_checks_sound`). -/
def emitEqArticle (law : EqLaw) : String := articleOf (lawEmit law)

/-- Whether an exported theorem is the law: no hypotheses, no definitions,
the conclusion is the HOL term of the law, and the one recorded assumption is
that same term with no hypotheses. Interned identifiers are erased first. -/
def exportsLaw (law : EqLaw) (th : Thm) : Bool :=
  match th.hyps, th.axioms, th.defs with
  | [], [a], [] =>
    a.hyps.isEmpty && tmBeq (eraseTm a.concl) (lawTm law).tm &&
      tmBeq (eraseTm th.concl) (lawTm law).tm
  | _, _, _ => false

theorem exportsLaw_spec {law : EqLaw} {th : Thm} (h : exportsLaw law th = true) :
    th.hyps = [] ∧ eraseTm th.concl = (lawTm law).tm ∧
      thAxs th.axioms th.defs = [([], (lawTm law).tm)] := by
  rcases th with ⟨hyps, concl, axs, defs⟩
  cases hyps with
  | cons _ _ => simp [exportsLaw] at h
  | nil =>
    cases axs with
    | nil => simp [exportsLaw] at h
    | cons a as =>
      cases as with
      | cons _ _ => simp [exportsLaw] at h
      | nil =>
        cases defs with
        | cons _ _ => simp [exportsLaw] at h
        | nil =>
          simp only [exportsLaw, Bool.and_eq_true, List.isEmpty_iff] at h
          obtain ⟨⟨h1, h2⟩, h3⟩ := h
          refine ⟨rfl, tmBeq_eq _ _ h3, ?_⟩
          simp [thAxs, axSeq, h1, tmBeq_eq _ _ h2]

/-! ## Reading the terms in a model -/

/-- The carrier of a type in a model. -/
abbrev Car (M : Model) (s : STy) : Type := semTy M.var M.op s.hol

def app1 {M : Model} {a b : STy} (f : Car M (.arr a b)) (x : Car M a) : Car M b :=
  (show Car M a → Car M b from f) x

def ofP {M : Model} (p : Prop) : Car M .bool := p

def asP {M : Model} (v : Car M .bool) : Prop := v

theorem ofP_congr {M : Model} {p q : Prop} (h : p ↔ q) : ofP (M := M) p = ofP q :=
  congrArg ofP (propext h)

/-- An undefined constant's value at a type. -/
def cst (M : Model) (n : OTName) (s : STy) : Car M s := M.const n .undef s.hol

def den (M : Model) {s : STy} (t : TTerm s) : Car M s := denote M (Γ := []) () t.wt

theorem den_tCn (M : Model) (n : OTName) (s : STy) : den M (tCn n s) = cst M n s := rfl

theorem den_tAp (M : Model) {a b : STy} (f : TTerm (.arr a b)) (x : TTerm a) :
    den M (tAp f x) = app1 (den M f) (den M x) := rfl

theorem den_tEq (M : Model) {s : STy} (l r : TTerm s) :
    den M (tEq l r) = ofP (den M l = den M r) := by
  change (M.const eqName .undef (arrowAt 0 s.hol (arrowAt 0 s.hol (boolAt 0))) :
    Car M s → Car M s → Prop) (den M l) (den M r) = _
  rw [M.eqStd s.hol 0 0 0]
  rfl

/-- A model reads the exported signature as `BitVec 64`: `enc`/`dec` identify
the carrier of `word64` with `BitVec 64`, `encN` names the numerals, and each
constant of the translation is the corresponding Lean operation on encoded
arguments. `T`, `F`, `~`, `/\` and `\/` are read standardly. Nothing is asked
of the free variables, of `encN` being injective, or of any other constant.
`repModel` with `repRep` is an instance. -/
structure Word64Rep (M : Model) where
  enc : BitVec 64 → Car M .w64
  dec : Car M .w64 → BitVec 64
  enc_dec : ∀ v, enc (dec v) = v
  dec_enc : ∀ w, dec (enc w) = w
  encN : Nat → Car M .num
  cT : cst M nT .bool = ofP True
  cF : cst M nF .bool = ofP False
  cNot : ∀ p : Prop, app1 (cst M nNot bUnTy) (ofP p) = ofP (¬ p)
  cAnd : ∀ p q : Prop, app1 (app1 (cst M nAnd bBinTy) (ofP p)) (ofP q) = ofP (p ∧ q)
  cOr : ∀ p q : Prop, app1 (app1 (cst M nOr bBinTy) (ofP p)) (ofP q) = ofP (p ∨ q)
  cZero : cst M nZero .num = encN 0
  cArithZero : cst M nArithZero .num = encN 0
  cBit1 : ∀ n, app1 (cst M nBit1 numUnTy) (encN n) = encN (2 * n + 1)
  cBit2 : ∀ n, app1 (cst M nBit2 numUnTy) (encN n) = encN (2 * n + 2)
  cNumeral : ∀ n, app1 (cst M nNumeral numUnTy) (encN n) = encN n
  cN2w : ∀ n, app1 (cst M nN2w n2wTy) (encN n) = enc (BitVec.ofNat 64 n)
  wAnd : ∀ a b, app1 (app1 (cst M nWAnd wBinTy) (enc a)) (enc b) = enc (a &&& b)
  wOr : ∀ a b, app1 (app1 (cst M nWOr wBinTy) (enc a)) (enc b) = enc (a ||| b)
  wXor : ∀ a b, app1 (app1 (cst M nWXor wBinTy) (enc a)) (enc b) = enc (a ^^^ b)
  wAdd : ∀ a b, app1 (app1 (cst M nWAdd wBinTy) (enc a)) (enc b) = enc (a + b)
  wSub : ∀ a b, app1 (app1 (cst M nWSub wBinTy) (enc a)) (enc b) = enc (a - b)
  wNot : ∀ a, app1 (cst M nWNot wUnTy) (enc a) = enc (~~~ a)
  wLo : ∀ a b, app1 (app1 (cst M nWLo wRelTy) (enc a)) (enc b) = ofP (a < b)

/-- The valuation a model gives the variables `x<i>`, read through `dec`. -/
def Word64Rep.env {M : Model} (R : Word64Rep M) (i : Nat) : BitVec 64 :=
  R.dec (M.fvar (xName i) STy.w64.hol)

theorem Word64Rep.enc_inj {M : Model} (R : Word64Rep M) {a b : BitVec 64}
    (h : R.enc a = R.enc b) : a = b := by
  have h' := congrArg R.dec h
  rwa [R.dec_enc, R.dec_enc] at h'

theorem den_bitsTm {M : Model} (R : Word64Rep M) (n : Nat) :
    den M (bitsTm n) = R.encN n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero =>
      rw [bitsTm]
      exact R.cArithZero
    | succ k =>
      rw [bitsTm]
      split
      · rw [den_tAp, ih (k / 2) (by omega), den_tCn, R.cBit1]
        congr 1
        omega
      · rw [den_tAp, ih (k / 2) (by omega), den_tCn, R.cBit2]
        congr 1
        omega

theorem den_numTm {M : Model} (R : Word64Rep M) (n : Nat) :
    den M (numTm n) = R.encN n := by
  unfold numTm
  split
  · rename_i h
    subst h
    exact R.cZero
  · rw [den_tAp, den_bitsTm R, den_tCn, R.cNumeral]

/-- A `Word64` term denotes the encoding of its Lean value. -/
theorem den_wHol {M : Model} (R : Word64Rep M) (t : WTerm) :
    den M (wHol t) = R.enc (t.eval R.env) := by
  induction t with
  | var i => exact (R.enc_dec _).symm
  | lit w =>
    show app1 (cst M nN2w n2wTy) (den M (numTm w.toNat)) = _
    rw [den_numTm R, R.cN2w]
    simp [WTerm.eval]
  | and a b iha ihb =>
    show app1 (app1 (cst M nWAnd wBinTy) (den M (wHol a))) (den M (wHol b)) = _
    rw [iha, ihb]
    exact R.wAnd _ _
  | or a b iha ihb =>
    show app1 (app1 (cst M nWOr wBinTy) (den M (wHol a))) (den M (wHol b)) = _
    rw [iha, ihb]
    exact R.wOr _ _
  | xor a b iha ihb =>
    show app1 (app1 (cst M nWXor wBinTy) (den M (wHol a))) (den M (wHol b)) = _
    rw [iha, ihb]
    exact R.wXor _ _
  | add a b iha ihb =>
    show app1 (app1 (cst M nWAdd wBinTy) (den M (wHol a))) (den M (wHol b)) = _
    rw [iha, ihb]
    exact R.wAdd _ _
  | sub a b iha ihb =>
    show app1 (app1 (cst M nWSub wBinTy) (den M (wHol a))) (den M (wHol b)) = _
    rw [iha, ihb]
    exact R.wSub _ _
  | not a iha =>
    show app1 (cst M nWNot wUnTy) (den M (wHol a)) = _
    rw [iha]
    exact R.wNot _

/-- A boolean term denotes the proposition that its Lean value is `true`. -/
theorem den_bHol {M : Model} (R : Word64Rep M) (t : BTerm) :
    den M (bHol t) = ofP (t.eval R.env = true) := by
  induction t with
  | tt => exact R.cT.trans (ofP_congr (by simp [BTerm.eval]))
  | ff => exact R.cF.trans (ofP_congr (by simp [BTerm.eval]))
  | not a iha =>
    show app1 (cst M nNot bUnTy) (den M (bHol a)) = _
    rw [iha, R.cNot]
    exact ofP_congr (by simp [BTerm.eval])
  | and a b iha ihb =>
    show app1 (app1 (cst M nAnd bBinTy) (den M (bHol a))) (den M (bHol b)) = _
    rw [iha, ihb, R.cAnd]
    exact ofP_congr (by simp [BTerm.eval])
  | or a b iha ihb =>
    show app1 (app1 (cst M nOr bBinTy) (den M (bHol a))) (den M (bHol b)) = _
    rw [iha, ihb, R.cOr]
    exact ofP_congr (by simp [BTerm.eval])
  | weq a b =>
    show den M (tEq (wHol a) (wHol b)) = _
    rw [den_tEq, den_wHol R, den_wHol R]
    exact ofP_congr ⟨fun h => decide_eq_true (R.enc_inj h),
      fun h => congrArg R.enc (of_decide_eq_true h)⟩
  | wlo a b =>
    show app1 (app1 (cst M nWLo wRelTy) (den M (wHol a))) (den M (wHol b)) = _
    rw [den_wHol R, den_wHol R, R.wLo]
    exact ofP_congr ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

theorem bool_prop_eq (a b : Bool) : ((a = true) = (b = true)) ↔ a = b := by
  cases a <;> cases b <;> simp

/-- The HOL term of a law holds in a model exactly when the law holds, in
Lean, at the valuation the model gives the variables. -/
theorem holds_lawTm_iff {M : Model} (R : Word64Rep M) (law : EqLaw) :
    Holds M (lawTm law).tm ↔ law.HoldsAt R.env := by
  rw [holds_of_wt M (lawTm law).wt]
  cases law with
  | word l r =>
    show asP (den M (tEq (wHol l) (wHol r))) ↔ _
    rw [den_tEq, den_wHol R, den_wHol R]
    exact ⟨fun h => R.enc_inj h, fun h => congrArg R.enc h⟩
  | bool l r =>
    show asP (den M (tEq (bHol l) (bHol r))) ↔ _
    rw [den_tEq, den_bHol R, den_bHol R]
    exact bool_prop_eq _ _

/-! ## Stability of the representation -/

theorem tySubst_hol (σ : String → HolType) : (s : STy) → tySubst σ s.hol = s.hol
  | .bool => by simp [STy.hol, boolAt, tySubst, tySubstList]
  | .one => by simp [STy.hol, tySubst, tySubstList]
  | .num => by simp [STy.hol, tySubst, tySubstList]
  | .arr a b => by
    simp [STy.hol, arrowAt, tySubst, tySubstList, tySubst_hol σ a, tySubst_hol σ b]
  | .bit0 a => by simp [STy.hol, tySubst, tySubstList, tySubst_hol σ a]
  | .cart a b => by simp [STy.hol, tySubst, tySubstList, tySubst_hol σ a, tySubst_hol σ b]

theorem cst_reindex (M : Model) (σ : String → HolType) (n : OTName) (s : STy) :
    HEq (cst (M.reindex σ) n s) (cst M n s) := by
  show HEq (cast (semTy_tySubst M.var M.op σ s.hol) (M.const n .undef (tySubst σ s.hol))) _
  exact (cast_heq _ _).trans (const_heq_of_eq M n .undef (tySubst_hol σ s))

/-- Revaluing the free variables keeps the representation. -/
def Word64Rep.setFvar {M : Model} (R : Word64Rep M)
    (φ : (n : OTName) → (ty : HolType) → semTy M.var M.op ty) : Word64Rep (M.setFvar φ) where
  enc := R.enc
  dec := R.dec
  enc_dec := R.enc_dec
  dec_enc := R.dec_enc
  encN := R.encN
  cT := R.cT
  cF := R.cF
  cNot := R.cNot
  cAnd := R.cAnd
  cOr := R.cOr
  cZero := R.cZero
  cArithZero := R.cArithZero
  cBit1 := R.cBit1
  cBit2 := R.cBit2
  cNumeral := R.cNumeral
  cN2w := R.cN2w
  wAnd := R.wAnd
  wOr := R.wOr
  wXor := R.wXor
  wAdd := R.wAdd
  wSub := R.wSub
  wNot := R.wNot
  wLo := R.wLo

/-- Rewrite a constant of the reindexed model to the original's and close
with the original's equation. The types of the signature are closed, so the
two carriers are the same. -/
local macro "reidx " M:term ", " σ:term ", " n:term ", " s:term ", " h:term : tactic =>
  `(tactic| (intros; rw [eq_of_heq (cst_reindex $M $σ $n $s)]; exact $h))

/-- Reading types through a type substitution keeps the representation: every
type of the signature is closed. -/
def Word64Rep.reindex {M : Model} (R : Word64Rep M) (σ : String → HolType) :
    Word64Rep (M.reindex σ) where
  enc := R.enc
  dec := R.dec
  enc_dec := R.enc_dec
  dec_enc := R.dec_enc
  encN := R.encN
  cT := by reidx M, σ, nT, .bool, R.cT
  cF := by reidx M, σ, nF, .bool, R.cF
  cNot := by reidx M, σ, nNot, bUnTy, R.cNot _
  cAnd := by reidx M, σ, nAnd, bBinTy, R.cAnd _ _
  cOr := by reidx M, σ, nOr, bBinTy, R.cOr _ _
  cZero := by reidx M, σ, nZero, .num, R.cZero
  cArithZero := by reidx M, σ, nArithZero, .num, R.cArithZero
  cBit1 := by reidx M, σ, nBit1, numUnTy, R.cBit1 _
  cBit2 := by reidx M, σ, nBit2, numUnTy, R.cBit2 _
  cNumeral := by reidx M, σ, nNumeral, numUnTy, R.cNumeral _
  cN2w := by reidx M, σ, nN2w, n2wTy, R.cN2w _
  wAnd := by reidx M, σ, nWAnd, wBinTy, R.wAnd _ _
  wOr := by reidx M, σ, nWOr, wBinTy, R.wOr _ _
  wXor := by reidx M, σ, nWXor, wBinTy, R.wXor _ _
  wAdd := by reidx M, σ, nWAdd, wBinTy, R.wAdd _ _
  wSub := by reidx M, σ, nWSub, wBinTy, R.wSub _ _
  wNot := by reidx M, σ, nWNot, wUnTy, R.wNot _
  wLo := by reidx M, σ, nWLo, wRelTy, R.wLo _ _

/-! ## Soundness -/

/-- A valid law, as an article assumption, is satisfied by every model that
reads the signature as `BitVec 64`: at every valuation of the free variables
and at every type instance. -/
theorem sat_lawTm {M : Model} (R : Word64Rep M) {law : EqLaw} (hValid : law.Valid) :
    Sat [([], (lawTm law).tm)] M := by
  refine ⟨fun φ q hq => ?_, fun σ φ q hq => ?_⟩
  · rw [List.mem_singleton.mp hq]
    exact fun _ => (holds_lawTm_iff (R.setFvar φ) law).mpr (hValid _)
  · rw [List.mem_singleton.mp hq]
    exact fun _ => (holds_lawTm_iff ((R.reindex σ).setFvar φ) law).mpr (hValid _)

/-- What acceptance of an emitted article means. Let `law` be valid in Lean,
let the OpenTheory kernel accept `emitEqArticle law`, and let `th` be an
exported theorem that `exportsLaw` identifies as the law. Then in every model
`M` that reads the signature as `BitVec 64`:

* the assumption the article records is satisfied by `M`, at every valuation
  of the free variables and every type instance (`Sat` quantifies over both),
  and this is where the Lean proof `hValid` is used;
* the exported sequent is true in `M`, by the kernel's soundness theorem
  `checkText_sat` applied to that satisfaction. -/
theorem emitEqArticle_checks_sound (law : EqLaw) (hValid : law.Valid)
    {r : Report} (hCheck : checkText (emitEqArticle law) = .ok r)
    {th : Thm} (hth : th ∈ r.exports) (hExact : exportsLaw law th = true)
    (M : Model) (R : Word64Rep M) :
    Sat (thAxs th.axioms th.defs) M ∧
      SeqTrue M (th.hyps.map eraseTm) (eraseTm th.concl) := by
  obtain ⟨_, _, hax⟩ := exportsLaw_spec hExact
  have hSat : Sat (thAxs th.axioms th.defs) M := hax ▸ sat_lawTm R hValid
  exact ⟨hSat, checkText_sat hCheck hth M hSat⟩

/-- The exported sequent, read back: it has no hypotheses, its conclusion is
the HOL term of the law, and that term's truth in `M` is the Lean equation at
the valuation `M` gives the variables. -/
theorem emitEqArticle_checks_holds (law : EqLaw) (hValid : law.Valid)
    {r : Report} (hCheck : checkText (emitEqArticle law) = .ok r)
    {th : Thm} (hth : th ∈ r.exports) (hExact : exportsLaw law th = true)
    (M : Model) (R : Word64Rep M) :
    Holds M (lawTm law).tm ∧ law.HoldsAt R.env := by
  have hSeq := (emitEqArticle_checks_sound law hValid hCheck hth hExact M R).2
  obtain ⟨hh, hc, _⟩ := exportsLaw_spec hExact
  rw [hh, hc] at hSeq
  have hHolds : Holds M (lawTm law).tm := hSeq (fun _ hm => by simp at hm)
  exact ⟨hHolds, (holds_lawTm_iff R law).mp hHolds⟩

/-! ## A model that reads the signature as `BitVec 64`

`Word64Rep` is inhabited. `repModel` interprets the type operator
`HOL4.fcp.cart` as `BitVec 64` and `HOL4.num.num` as `Nat`, every other
operator as `Unit`, and sets the constants of the signature to the Lean
operations. It reads `cart` as `BitVec 64` at every pair of arguments, not
only at `word64`; no other instance of `cart` occurs in an emitted article.
-/

def repOp : OpInterp := fun name _ _ =>
  if name = nCart then BitVec 64 else if name = nNum then Nat else Unit

theorem repOp_ne (n : OTName) (p : TyProv) (As : List Type)
    (_ : ∀ A, A ∈ As → Nonempty A) : Nonempty (repOp n p As) := by
  unfold repOp
  split
  · exact ⟨0#64⟩
  · split
    · exact ⟨(0 : Nat)⟩
    · exact ⟨()⟩

def repV : NeVar := ⟨fun _ => Unit, fun _ => ⟨()⟩⟩

/-- Lean equality for `=`, an arbitrary element for every other constant. -/
noncomputable def repBase : Model where
  var := repV.1
  op := repOp
  const := stdConst repV repOp repOp_ne
  fvar := fun _ ty => Classical.choice (semTy_nonempty repV.1 repOp repV.2 repOp_ne ty)
  eqStd := fun α i j k => by
    unfold stdConst
    rw [eqAt?_std]

abbrev C0 (s : STy) : Type := Car repBase s

def rW (w : BitVec 64) : C0 .w64 := w
def unW (v : C0 .w64) : BitVec 64 := v
def rN (n : Nat) : C0 .num := n
def rW1 (f : BitVec 64 → BitVec 64) : C0 wUnTy := f
def rW2 (f : BitVec 64 → BitVec 64 → BitVec 64) : C0 wBinTy := f
def rWRel (f : BitVec 64 → BitVec 64 → Prop) : C0 wRelTy := f
def rN1 (f : Nat → Nat) : C0 numUnTy := f
def rN2w (f : Nat → BitVec 64) : C0 n2wTy := f
def rB0 (p : Prop) : C0 .bool := p
def rB1 (f : Prop → Prop) : C0 bUnTy := f
def rB2 (f : Prop → Prop → Prop) : C0 bBinTy := f

open Classical in
/-- `M` with one constant instance set to `v`. -/
noncomputable def setConstAt (M : Model) (n₀ : OTName) (hne : n₀ ≠ eqName)
    (p₀ : CProv) (ty₀ : HolType) (v : semTy M.var M.op ty₀) : Model where
  var := M.var
  op := M.op
  fvar := M.fvar
  const := fun n prov ty =>
    if h : n = n₀ ∧ prov = p₀ ∧ ty = ty₀ then cast (congrArg (semTy M.var M.op) h.2.2.symm) v
    else M.const n prov ty
  eqStd := fun α iArr iArrB iBool => by
    have hnot : ¬ (eqName = n₀ ∧ CProv.undef = p₀ ∧
        arrowAt iArr α (arrowAt iArrB α (boolAt iBool)) = ty₀) := fun hc => hne hc.1.symm
    rw [dite_eq_right hnot]
    exact M.eqStd α iArr iArrB iBool

/-- `M` with the undefined constant `n` at type `s` set to `v`. -/
noncomputable def sc (M : Model) (n : OTName) (hne : n ≠ eqName) (s : STy) (v : Car M s) :
    Model :=
  setConstAt M n hne .undef s.hol v

open Classical in
theorem cst_sc_same (M : Model) (n : OTName) (hne : n ≠ eqName) (s : STy) (v : Car M s) :
    cst (sc M n hne s v) n s = v := by
  show (if h : n = n ∧ CProv.undef = CProv.undef ∧ s.hol = s.hol then
    cast (congrArg (semTy M.var M.op) h.2.2.symm) v else M.const n .undef s.hol) = v
  rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
  rfl

open Classical in
theorem cst_sc_other (M : Model) (n₀ : OTName) (hne : n₀ ≠ eqName) (s₀ : STy) (v : Car M s₀)
    (n : OTName) (s : STy) (h : n ≠ n₀) : cst (sc M n₀ hne s₀ v) n s = cst M n s :=
  dite_eq_right (fun hc => h hc.1)

noncomputable def repModel : Model :=
  sc (sc (sc (sc (sc (sc (sc (sc (sc (sc (sc (sc (sc (sc (sc (sc (sc (sc repBase
    nT (by decide) .bool (rB0 True))
    nF (by decide) .bool (rB0 False))
    nNot (by decide) bUnTy (rB1 Not))
    nAnd (by decide) bBinTy (rB2 And))
    nOr (by decide) bBinTy (rB2 Or))
    nZero (by decide) .num (rN 0))
    nArithZero (by decide) .num (rN 0))
    nBit1 (by decide) numUnTy (rN1 fun n => 2 * n + 1))
    nBit2 (by decide) numUnTy (rN1 fun n => 2 * n + 2))
    nNumeral (by decide) numUnTy (rN1 fun n => n))
    nN2w (by decide) n2wTy (rN2w (BitVec.ofNat 64)))
    nWAnd (by decide) wBinTy (rW2 fun a b => a &&& b))
    nWOr (by decide) wBinTy (rW2 fun a b => a ||| b))
    nWXor (by decide) wBinTy (rW2 fun a b => a ^^^ b))
    nWAdd (by decide) wBinTy (rW2 fun a b => a + b))
    nWSub (by decide) wBinTy (rW2 fun a b => a - b))
    nWNot (by decide) wUnTy (rW1 fun a => ~~~ a))
    nWLo (by decide) wRelTy (rWRel fun a b => a < b)

/-- Walk the chain of `sc` down to the constant asked for. -/
local macro "rep_cst" : tactic =>
  `(tactic| (unfold repModel
             repeat (first
               | exact cst_sc_same _ _ _ _ _
               | refine (cst_sc_other _ _ _ _ _ _ _ (by decide)).trans ?_)))

local macro "rep_field " n:term ", " s:term ", " v:term : tactic =>
  `(tactic| (intros; rw [show cst repModel $n $s = $v by rep_cst]; try rfl))

noncomputable def repRep : Word64Rep repModel where
  enc := rW
  dec := unW
  enc_dec := fun _ => rfl
  dec_enc := fun _ => rfl
  encN := rN
  cT := by rep_field nT, .bool, rB0 True
  cF := by rep_field nF, .bool, rB0 False
  cNot := by rep_field nNot, bUnTy, rB1 Not
  cAnd := by rep_field nAnd, bBinTy, rB2 And
  cOr := by rep_field nOr, bBinTy, rB2 Or
  cZero := by rep_field nZero, .num, rN 0
  cArithZero := by rep_field nArithZero, .num, rN 0
  cBit1 := by rep_field nBit1, numUnTy, (rN1 fun n => 2 * n + 1)
  cBit2 := by rep_field nBit2, numUnTy, (rN1 fun n => 2 * n + 2)
  cNumeral := by rep_field nNumeral, numUnTy, (rN1 fun n => n)
  cN2w := by rep_field nN2w, n2wTy, rN2w (BitVec.ofNat 64)
  wAnd := by rep_field nWAnd, wBinTy, (rW2 fun a b => a &&& b)
  wOr := by rep_field nWOr, wBinTy, (rW2 fun a b => a ||| b)
  wXor := by rep_field nWXor, wBinTy, (rW2 fun a b => a ^^^ b)
  wAdd := by rep_field nWAdd, wBinTy, (rW2 fun a b => a + b)
  wSub := by rep_field nWSub, wBinTy, (rW2 fun a b => a - b)
  wNot := by rep_field nWNot, wUnTy, (rW1 fun a => ~~~ a)
  wLo := by rep_field nWLo, wRelTy, (rWRel fun a b => a < b)

/-- A valid law's HOL term is true in `repModel`, and a law whose HOL term is
true there holds at the valuation `repModel` gives the variables. -/
theorem repModel_holds_iff (law : EqLaw) :
    Holds repModel (lawTm law).tm ↔ law.HoldsAt repRep.env :=
  holds_lawTm_iff repRep law

/-! ## Acceptance of concrete articles -/

/-- The article is accepted and exports exactly the law. -/
def acceptsExactly (law : EqLaw) : Bool :=
  match checkText (emitEqArticle law) with
  | .ok r =>
    match r.exports with
    | [th] => exportsLaw law th
    | _ => false
  | .error _ => false

/-- `(x0 ||| x1) ||| x1 = x0 ||| x1` -/
def or_idem_absorb : EqLaw :=
  .word (.or (.or (.var 0) (.var 1)) (.var 1)) (.or (.var 0) (.var 1))

theorem or_idem_absorb_valid : or_idem_absorb.Valid := by
  intro env
  show (env 0 ||| env 1) ||| env 1 = env 0 ||| env 1
  rw [BitVec.or_assoc, BitVec.or_self]

/-- `x0 ||| x1 = x1 ||| x0` -/
def or_comm : EqLaw := .word (.or (.var 0) (.var 1)) (.or (.var 1) (.var 0))

theorem or_comm_valid : or_comm.Valid := fun env => BitVec.or_comm (env 0) (env 1)

/-- `(x0 + x1) - x1 = x0` -/
def add_sub_cancel : EqLaw := .word (.sub (.add (.var 0) (.var 1)) (.var 1)) (.var 0)

theorem add_sub_cancel_valid : add_sub_cancel.Valid :=
  fun env => BitVec.add_sub_cancel (env 0) (env 1)

/-- `(x0 <₊ x0) = F` -/
def lo_irrefl : EqLaw := .bool (.wlo (.var 0) (.var 0)) .ff

theorem lo_irrefl_valid : lo_irrefl.Valid :=
  fun env => decide_eq_false (BitVec.lt_irrefl (env 0))

/-- `(x0 = x1) = (x1 = x0)`, an equation between booleans. -/
def weq_comm : EqLaw := .bool (.weq (.var 0) (.var 1)) (.weq (.var 1) (.var 0))

theorem weq_comm_valid : weq_comm.Valid := by
  intro env
  show decide (env 0 = env 1) = decide (env 1 = env 0)
  exact decide_eq_decide.mpr ⟨Eq.symm, Eq.symm⟩

/-- `x0 &&& 0w = 0w`, with the numeral `0`. -/
def and_zero : EqLaw := .word (.and (.var 0) (.lit 0)) (.lit 0)

theorem and_zero_valid : and_zero.Valid := fun env => BitVec.and_zero (x := env 0)

/-- `x0 + 5w = 5w + x0`, with the numeral `NUMERAL (BIT1 (BIT2 ZERO))`. -/
def add_five_comm : EqLaw := .word (.add (.var 0) (.lit 5)) (.add (.lit 5) (.var 0))

theorem add_five_comm_valid : add_five_comm.Valid := fun env => BitVec.add_comm (env 0) 5

#guard acceptsExactly or_idem_absorb
#guard okPp (emitEqArticle or_idem_absorb) == some
  ["|- ((= ((HOL4.words.word_or ((HOL4.words.word_or x0) x1)) x1)) ((HOL4.words.word_or x0) x1))"]

#guard acceptsExactly or_comm
#guard okPp (emitEqArticle or_comm) == some
  ["|- ((= ((HOL4.words.word_or x0) x1)) ((HOL4.words.word_or x1) x0))"]

#guard acceptsExactly add_sub_cancel
#guard okPp (emitEqArticle add_sub_cancel) == some
  ["|- ((= ((HOL4.words.word_sub ((HOL4.words.word_add x0) x1)) x1)) x0)"]

#guard acceptsExactly lo_irrefl
#guard okPp (emitEqArticle lo_irrefl) == some
  ["|- ((= ((HOL4.words.word_lo x0) x0)) HOL4.bool.F)"]

#guard acceptsExactly weq_comm
#guard okPp (emitEqArticle weq_comm) == some
  ["|- ((= ((= x0) x1)) ((= x1) x0))"]

#guard acceptsExactly and_zero
#guard okPp (emitEqArticle and_zero) == some
  ["|- ((= ((HOL4.words.word_and x0) (HOL4.words.n2w HOL4.num.0))) (HOL4.words.n2w HOL4.num.0))"]

#guard acceptsExactly add_five_comm
#guard okPp (emitEqArticle add_five_comm) == some
  ["|- ((= ((HOL4.words.word_add x0) (HOL4.words.n2w (HOL4.arithmetic.NUMERAL (HOL4.arithmetic.BIT1 (HOL4.arithmetic.BIT2 HOL4.arithmetic.ZERO)))))) ((HOL4.words.word_add (HOL4.words.n2w (HOL4.arithmetic.NUMERAL (HOL4.arithmetic.BIT1 (HOL4.arithmetic.BIT2 HOL4.arithmetic.ZERO))))) x0))"]

/-- `exportsLaw` tells the laws apart: the export of `or_comm` is not
`or_idem_absorb`. -/
def exportsOther (emitted asked : EqLaw) : Bool :=
  match checkText (emitEqArticle emitted) with
  | .ok r => r.exports.any (exportsLaw asked)
  | .error _ => false

#guard !exportsOther or_comm or_idem_absorb
#guard !exportsOther weq_comm lo_irrefl
#guard exportsOther or_comm or_comm

/-! ## The strict importer -/

/-- A theorem the strict importer admits: it records no article assumption. -/
def strictThm (th : Thm) : Bool := th.axioms.isEmpty

/-- The strict importer: the kernel accepts the article, and no exported theorem records an
assumption. -/
def checkTextStrict (text : String) : Except String Report :=
  match checkText text with
  | .ok r =>
    if r.exports.all strictThm then .ok r
    else .error "strict import: an exported theorem records an article assumption"
  | .error e => .error e

theorem checkTextStrict_ok {text : String} {r : Report} (h : checkTextStrict text = .ok r) :
    checkText text = .ok r ∧ ∀ th, th ∈ r.exports → th.axioms = [] := by
  unfold checkTextStrict at h
  cases hc : checkText text with
  | error e => simp [hc] at h
  | ok r' =>
    simp only [hc] at h
    split at h
    · rename_i hall
      cases h
      exact ⟨rfl, fun th hth => by
        have := List.all_eq_true.mp hall th hth
        simpa [strictThm] using this⟩
    · cases h

/-- **What the strict importer accepts needs no assumption.** An exported theorem that records
no definition holds in every model, with no reading of any constant assumed. -/
theorem checkTextStrict_sound {text : String} {r : Report} (h : checkTextStrict text = .ok r)
    {th : Thm} (hth : th ∈ r.exports) (hdefs : th.defs = []) (M : Model) :
    SeqTrue M (th.hyps.map eraseTm) (eraseTm th.concl) := by
  obtain ⟨hc, hax⟩ := checkTextStrict_ok h
  refine checkText_sat hc hth M ?_
  rw [hax th hth, hdefs]
  exact ⟨fun _ q hq => by simp [thAxs] at hq, fun _ _ q hq => by simp [thAxs] at hq⟩

/-- The exported theorem of a law's article records an assumption. -/
theorem exportsLaw_not_strict {law : EqLaw} {th : Thm} (h : exportsLaw law th = true) :
    strictThm th = false := by
  rcases th with ⟨hyps, concl, axs, defs⟩
  cases axs with
  | nil => cases hyps <;> simp [exportsLaw] at h
  | cons a as => rfl

/-- **The strict importer refuses the article of every law**, true or false: the article proves
nothing, it assumes. -/
theorem emitEqArticle_strict_rejected (law : EqLaw) {r : Report}
    (hCheck : checkText (emitEqArticle law) = .ok r) {th : Thm} (hth : th ∈ r.exports)
    (hExact : exportsLaw law th = true) (r' : Report) :
    checkTextStrict (emitEqArticle law) ≠ .ok r' := by
  intro h
  obtain ⟨hc, hax⟩ := checkTextStrict_ok h
  rw [hCheck] at hc
  cases hc
  have := exportsLaw_not_strict hExact
  rw [strictThm, hax th hth] at this
  cases this

/-- The strict importer refuses the article. -/
def strictRefuses (law : EqLaw) : Bool :=
  match checkTextStrict (emitEqArticle law) with
  | .ok _ => false
  | .error _ => true

/-! ## Teeth -/

/-- `x0 + x1 = x0`. -/
def add_absorb_bad : EqLaw := .word (.add (.var 0) (.var 1)) (.var 0)

theorem add_absorb_bad_not_valid : ¬ add_absorb_bad.Valid := by
  intro h
  have h1 : (1#64 + 1#64 : BitVec 64) = 1#64 := h (fun _ => 1#64)
  exact absurd h1 (by decide)

-- The kernel accepts the article of the false law too: `axiom` assumes, it
-- does not prove. What fails is the hypothesis `EqLaw.Valid`.
#guard acceptsExactly add_absorb_bad

-- The strict importer refuses it, and the article of a true law with it.
#guard strictRefuses add_absorb_bad
#guard strictRefuses or_comm

open Classical in
/-- The valuation that gives every `word64` variable the value `w`. -/
noncomputable def constVal {M : Model} (R : Word64Rep M) (w : BitVec 64)
    (n : OTName) (ty : HolType) : semTy M.var M.op ty :=
  if h : ty = STy.w64.hol then h ▸ R.enc w else M.fvar n ty

theorem constVal_w64 {M : Model} (R : Word64Rep M) (w : BitVec 64) (n : OTName) :
    constVal R w n STy.w64.hol = R.enc w := by
  unfold constVal
  rw [dite_eq_left rfl]

/-- The assumption recorded by the article of the false law is not satisfied
by any model that reads the signature as `BitVec 64`: at `x0 = x1 = 1` the
term is false. -/
theorem add_absorb_bad_unsat {M : Model} (R : Word64Rep M) :
    ¬ Sat [([], (lawTm add_absorb_bad).tm)] M := by
  intro hSat
  have hHolds := hSat.1 (constVal R 1#64) _ (List.mem_singleton.mpr rfl) (fun _ hm => by simp at hm)
  have hAt := (holds_lawTm_iff (R.setFvar (constVal R 1#64)) add_absorb_bad).mp hHolds
  have hEnv : ∀ i, (R.setFvar (constVal R 1#64)).env i = 1#64 := fun i => by
    show R.dec (constVal R 1#64 (xName i) STy.w64.hol) = _
    rw [constVal_w64, R.dec_enc]
  have h1 : (1#64 + 1#64 : BitVec 64) = 1#64 := by
    have h2 : (R.setFvar (constVal R 1#64)).env 0 + (R.setFvar (constVal R 1#64)).env 1 =
        (R.setFvar (constVal R 1#64)).env 0 := hAt
    rwa [hEnv 0, hEnv 1] at h2
  exact absurd h1 (by decide)

/-- An ill-typed variant of the article: `=` at `word64 -> bool -> bool`,
applied to a word and a boolean. -/
def emitMixedEq (l : WTerm) (r : BTerm) : String :=
  articleOf (eAp (eAp (eCn eqName (.arr .w64 (.arr .bool .bool))) (wEmit l)) (bEmit r))

#guard errHas (emitMixedEq (.var 0) .tt) "not an instance of the constant's type"
#guard (okPp (emitMixedEq (.var 0) .tt) { weakConstTerm := true }).isSome

/-- A word operator applied to a boolean. -/
def emitWordOfBool : String :=
  articleOf (eEq .w64 (eAp (eCn nWNot wUnTy) (bEmit .tt)) (wEmit (.var 0)))

#guard errHas emitWordOfBool "argument type mismatch"

end PanZk.Bushel.HolExport

/--
info: 'PanZk.Bushel.HolExport.emitEqArticle_checks_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Bushel.HolExport.emitEqArticle_checks_sound

/--
info: 'PanZk.Bushel.HolExport.emitEqArticle_checks_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Bushel.HolExport.emitEqArticle_checks_holds

/--
info: 'PanZk.Bushel.HolExport.repRep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Bushel.HolExport.repRep

/--
info: 'PanZk.Bushel.HolExport.add_absorb_bad_unsat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Bushel.HolExport.add_absorb_bad_unsat
