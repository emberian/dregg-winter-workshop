import Dsig.Sheetpan.Fibers
import Dsig.Sheetpan.FoldCoset
import Dsig.Sheetpan.ForestSound
import Dsig.BinField.ChallengeFieldAlg
import Dsig.Spine.BinPcsVerifyEval

/-!
# `Dsig.Sheetpan.FiberReading`: rows of `Fibers` as equations

Tables are read as `dsig-sheetpan` reads them: the five low words of a slot
are the limbs of a `BinExt320` element, a single word is an element of
`GF(2^64)` (`el`), and `frob k` is `k` squarings. A row of a satisfied piece
is then an equation between such elements, and a schedule number selects one
list of items.
-/

namespace Dsig.Sheetpan.FibersSound

open Lean.Grind
open Dsig.BinField Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Spine.BinPcsVerify (twBases twiddle point foldPair foldFiber foldFiberGo Subspaces mulG)
open Dsig.Spine.BinPcsVerifyEval (mulG_eq ofLimb0_mul ofLimb0_add ofLimb0_one)
open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Fibers
open Dsig.Sheetpan.Forest (P lin)
open Dsig.Sheetpan.ForestSound (tsum lin_eval limbs_zero)
open Dsig.Sheetpan.FoldCoset (G bits low row f f_add)

set_option autoImplicit false

abbrev E := BinExt320
local instance instE : CommRing E := ChallengeField.instGrindCommRingE bin320

/-! ## The reading -/

/-- Words as `dsig-binfield` reads them. `PanZk.Zkvm.CyclePieces.reading` is this. -/
def reading : Decode E where
  ext a b c d e := BinExt320.ofWords a.toNat b.toNat c.toNat d.toNat e.toNat
  gf a := BinExt320.ofWords a.toNat 0 0 0 0
  frob k x := x ^ 2 ^ k

theorem self_add (x : E) : x + x = 0 := ChallengeField.add_self bin320 x

theorem lawful : reading.Lawful where
  zero := by decide +kernel
  frob _ _ := rfl
  char2 := self_add

/-- What the shift codes of the pieces mean. -/
structure Shifts (ops : Nat → UInt64 → UInt64) : Prop where
  id : ∀ x, ops 0 x = x
  sll : ∀ n x, n < 64 → ops (sll n) x = x <<< UInt64.ofNat n
  srl : ∀ n x, n < 64 → ops (srl n) x = x >>> UInt64.ofNat n
  sar : ∀ x, ops (sar 63) x = if x.toNat.testBit 63 then 0xffffffffffffffff else 0

/-- A word as an element of `GF(2^64)`. -/
def el (x : UInt64) : G := GF2_64.ofNat x.toNat

theorem el_xor (x y : UInt64) : el (x ^^^ y) = el x + el y := by
  rw [el, UInt64.toNat_xor, FoldCoset.ofNat_xor]; rfl

theorem el_ofNat (g : G) : el (UInt64.ofNat g.val) = g := by
  have := g.isLt
  rw [el, UInt64.toNat_ofNat_of_lt' (by exact this), GF2_64.ofNat_val]

theorem el_zero : el 0 = 0 := rfl

theorem gf_eq (x : UInt64) : reading.gf x = ofLimb0 (el x) := rfl

theorem word_eval (g : G) : Limbs.eval reading (word g) = ofLimb0 g := by
  show (ofLimb0 (el (UInt64.ofNat g.val)) : E) = _
  rw [el_ofNat]

theorem up_add (a b : G) : (ofLimb0 (a + b) : E) = ofLimb0 a + ofLimb0 b := ofLimb0_add a b
theorem up_mul (a b : G) : (ofLimb0 (a * b) : E) = ofLimb0 a * ofLimb0 b := ofLimb0_mul a b
theorem up_one : (ofLimb0 (1 : G) : E) = 1 := ofLimb0_one
theorem up_zero : (ofLimb0 (0 : G) : E) = 0 := by decide +kernel
theorem up_inj {a b : G} (h : (ofLimb0 a : E) = ofLimb0 b) : a = b :=
  List.head_eq_of_cons_eq (congrArg Subtype.val h)

/-! ## Rows -/

section rows
variable {w : Seg} {sv l : Nat} {ps env : List Nat}

theorem eval_gf (i n : Nat) :
    Term.eval reading sv w l ((gf i n).inst ps env) = (ofLimb0 (el (w (l * 2 ^ (sv + 3) + i))) : E) ^ 2 ^ n := by
  show (ofLimb0 (el (w ((l * 2 ^ sv + i / 8) * 8 + i % 8))) : E) ^ 2 ^ n = _
  rw [show (l * 2 ^ sv + i / 8) * 8 + i % 8 = l * 2 ^ (sv + 3) + i by
    rw [Nat.pow_add, show 2 ^ 3 = 8 from rfl, ← Nat.mul_assoc]; omega]

theorem pow_one' (x : E) : x ^ 2 ^ 0 = x := by grind
theorem pow_two' (x : E) : x ^ 2 ^ 1 = x * x := by grind

theorem eval_word (i : Nat) :
    Term.eval reading sv w l ((gf i).inst ps env) = ofLimb0 (el (w (l * 2 ^ (sv + 3) + i))) := by
  rw [eval_gf, pow_one']

theorem eval_slot (e : Ex) :
    Term.eval reading sv w l (({ slot := e } : TTerm).inst ps env) = cell reading sv w l (e.eval ps env) :=
  pow_one' _

theorem eval_coin (i : Nat) :
    Term.eval reading sv w l ((coin i).inst ps env) = cell reading sv w coins i := pow_one' _

theorem tsum_cons (t : TTerm) (ts : List TTerm) :
    tsum reading sv w l ps env (t :: ts) = Term.eval reading sv w l (t.inst ps env) + tsum reading sv w l ps env ts :=
  rfl
theorem tsum_nil : tsum reading sv w l ps env [] = 0 := rfl
theorem tsum_append (a b : List TTerm) :
    tsum reading sv w l ps env (a ++ b) = tsum reading sv w l ps env a + tsum reading sv w l ps env b := by
  induction a with
  | nil => rw [List.nil_append, tsum_nil]; grind
  | cons t a ih => rw [List.cons_append, tsum_cons, tsum_cons, ih]; grind

theorem k0 : Limbs.eval reading {} = 0 := limbs_zero lawful

/-- A row over `lin` forms, on an active lane. -/
theorem row_sum {start count : Ex} {a b c : List TTerm} {ka kb kc : Limbs} {dst : Option Ex}
    (h : (({ start, count, a := lin a ka, b := lin b kb, c := lin c kc, dst } : TRow).inst ps env).Holds reading sv w)
    (h1 : start.eval ps env ≤ l) (h2 : l < start.eval ps env + count.eval ps env) :
    tsum reading sv w l ps env c + Limbs.eval reading kc =
      (tsum reading sv w l ps env a + Limbs.eval reading ka) *
        (tsum reading sv w l ps env b + Limbs.eval reading kb) := by
  have r := h l h1 h2
  simp only [TRow.inst, lin_eval lawful] at r
  have := self_add (tsum reading sv w l ps env c + Limbs.eval reading kc)
  grind

/-- The terms of a word form of the pieces, as a sum over their list. -/
theorem wlin_eval (ops : Nat → UInt64 → UInt64) (wv : Nat) (ts : List TWTerm) (c : Nat) :
    ((wlin ts c).inst ps env).eval ops wv w l =
      ts.foldl (fun acc t => acc ^^^ ops (t.op.eval ps env)
        (w ((t.lane.inst ps env).resolve l * 2 ^ wv + t.word.eval ps env))) (UInt64.ofNat c) := by
  simp only [wlin, TWLin.inst, eval_ofList, WLin.eval, List.foldl_map]
  rfl

end rows

/-! ## Items -/

theorem bySched_eval {α β : Type} (inst : List Nat → List Nat → α → β) (sel : Ex) (g : Sched → Many α)
    (ps env : List Nat) (hs : sel.eval ps env < 2) :
    (bySched sel g).eval inst ps env = (g (.of (sel.eval ps env))).eval inst ps env := by
  rcases show sel.eval ps env = 0 ∨ sel.eval ps env = 1 by omega with h | h <;>
    simp [bySched, Many.eval, Ex.eval, h]

section items
variable {seg : Nat → Seg} {ps : List Nat} {xs : List TItem} {p : Piece}
  (hp : p.items = xs.map (TItem.inst ps []))
include hp

theorem region_holds {r : TRegion} (h : p.Holds reading seg) (hr : .region r ∈ xs) :
    (r.inst ps []).Holds reading (seg (r.seg.eval ps [])) :=
  h.1 _ (List.mem_filterMap.2 ⟨.region (r.inst ps []), hp ▸ List.mem_map_of_mem hr, rfl⟩)

theorem link_holds {l : TLink} (h : p.Holds reading seg) (hl : .link l ∈ xs) : (l.inst ps []).Holds seg :=
  h.2 _ (List.mem_filterMap.2 ⟨.link (l.inst ps []), hp ▸ List.mem_map_of_mem hl, rfl⟩)

theorem word_holds {ops : Nat → UInt64 → UInt64} {r : TWRegion} (h : p.WordsHold ops seg) (hr : .word r ∈ xs) :
    (r.inst ps []).Holds ops seg :=
  h _ (List.mem_filterMap.2 ⟨.word (r.inst ps []), hp ▸ List.mem_map_of_mem hr, rfl⟩)
end items

/-! ## Schedules -/

/-- What the arithmetic of a schedule needs. -/
structure Good (s : Sched) : Prop where
  pos : ∀ st, st < 3 → 1 ≤ s.depth st
  small : s.steps ≤ 13
  base : ∀ i, i < s.steps → f (s.basis i 0) ≠ 0

/-- The draw's fiber in the tree of stage `st`: the low bits of the raw word,
    less the places in the fibers of the later stages up to `st`. -/
def index (s : Sched) (raw : UInt64) (st : Nat) : Nat :=
  raw.toNat % 2 ^ (s.dom - s.k0) / 2 ^ (s.start (st + 1) - s.k0)

theorem start_succ (s : Sched) (st : Nat) (h : st < 3) : s.start (st + 1) = s.start st + s.depth st := by
  rcases show st = 0 ∨ st = 1 ∨ st = 2 by omega with rfl | rfl | rfl <;> simp [Sched.start, Sched.depth]

end Dsig.Sheetpan.FibersSound
