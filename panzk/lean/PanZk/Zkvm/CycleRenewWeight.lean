-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleRenewExpanded

/-! # Degree of the expanded D12 mask carry

Slot zero evaluates the two placed word systems. Write the sums term by
term, before the native evaluator collects common shifts. Each coefficient
of a cubic is a separate quintic on a Cycle line. In particular the two
differences in the last limb are squared in the quintic field.

This computes the polynomial on the registered rows and bounds it even
away from valid endpoints. Matching a grouped native evaluation to this
sum and decoding the five limbs at a valid endpoint are separate claims.
-/

namespace PanZk.Zkvm.CycleRenewWeight

open CycleBase (ι)
open LineFold CycleVerifiedStep CycleSound CycleWork
open TransparentHiding (Rows)
open BankedSpendReceiver (PlacedRows spend products linears termsOf constsOf)

set_option autoImplicit false

private structure Limb (n : Nat) where
  val : (ι → E) → E
  bound : Bounded n val

private structure Cubic (n : Nat) where
  a : Limb n
  b : Limb n
  c : Limb n

variable {m n : Nat}

private def Limb.add (a b : Limb n) : Limb n :=
  ⟨fun x => a.val x + b.val x, a.bound.add b.bound⟩

private def Limb.mul (a : Limb m) (b : Limb n) : Limb (m+n) :=
  ⟨fun x => a.val x * b.val x, a.bound.times b.bound⟩

private def Limb.up (a : Limb m) (le : m ≤ n) : Limb n :=
  ⟨a.val, a.bound.le le⟩

private def fixed (c : E) : Limb 0 := ⟨fun _ => c, LineFold.const c⟩

private def coordinate (i : Nat) : Limb 1 :=
  if hi : i < 222 then ⟨fun x => x ⟨i,hi⟩, LineFold.coord _⟩ else (fixed 0).up (by decide)

private def arg (i : Nat) : Cubic 1 :=
  ⟨coordinate (3*i), coordinate (3*i+1), coordinate (3*i+2)⟩

private def Cubic.up (a : Cubic m) (le : m ≤ n) : Cubic n :=
  ⟨a.a.up le, a.b.up le, a.c.up le⟩

private def zero : Cubic 0 := ⟨fixed 0, fixed 0, fixed 0⟩
private def unit : Cubic 0 := ⟨fixed 1, fixed 0, fixed 0⟩

private def Cubic.add (a b : Cubic n) : Cubic n :=
  ⟨a.a.add b.a, a.b.add b.b, a.c.add b.c⟩

/-- Six products followed by reduction modulo X³ + X + 1. -/
private def Cubic.mul (a : Cubic m) (b : Cubic n) : Cubic (m+n) :=
  let x := a.a.mul b.a
  let y := a.b.mul b.b
  let z := a.c.mul b.c
  let xy := (a.a.add a.b).mul (b.a.add b.b)
  let xz := (a.a.add a.c).mul (b.a.add b.c)
  let yz := (a.b.add a.c).mul (b.b.add b.c)
  ⟨((x.add y).add z).add yz, (x.add xy).add yz, (x.add y).add xz⟩

private def total {α : Type} (xs : List α) (f : α → Cubic n) : Cubic n :=
  xs.foldl (fun a i => a.add (f i)) (zero.up (Nat.zero_le n))

/-- Entry i of the low-bit-first equality table on n consecutive triples. -/
private def entry (start i : Nat) : (n : Nat) → Cubic n
  | 0 => unit
  | n+1 =>
    let a := entry start i n
    let hi := a.mul (arg (start+n))
    if i.testBit n then hi else (a.up (Nat.le_succ _)).add hi

private def gamma := arg 36

private def side (j : Nat) : Cubic 2 :=
  if j = 0 then unit.up (by decide) else if j = 1 then gamma.up (by decide) else gamma.mul gamma

private def kernel (start op : Nat) : Cubic 12 :=
  total (List.range 64) fun dst =>
    match Dsig.Sheetpan.srcBit op dst with
    | none => zero.up (by decide)
    | some src => (entry start dst 6).mul (entry 37 src 6)

/-- Product and linear rows have 14 and 10 row-index bits respectively.
The six low row bits select a bit within the word. The last fourteen
triples (43 to 56) select a committed word. -/
private def weight (rs : Rows) (start dim : Nat) : Cubic (dim+14+2+12) :=
  total rs.terms fun t =>
    let row := entry (start+6) t.2.2.2 dim
    let word := entry 43 t.1 14
    ((row.mul word).mul (side t.2.2.1)).mul (kernel start t.2.1)

private def offset (rs : Rows) (start dim : Nat) : Cubic (dim+6+2) :=
  total rs.constants fun c =>
    let row := entry (start+6) c.2.2 dim
    let bits := total (TransparentRows.bitsOf c.2.1) fun j => entry start j 6
    (row.mul bits).mul (side c.1)

/-- The native packing uses the first trace-dual coefficient and the
quintic generator Y. Coordinates 171 and 172 supply the two constant
limbs which do not fit next to the weight. -/
private def packed (w : Cubic 42) (c : Cubic 22) : Limb 44 :=
  let alpha := fixed (Dsig.BinField.BinExt320.ofWords
    (Dsig.Spine.BinPcsVerify.dualLit.getD 0 0) 0 0 0 0)
  let y := fixed (Dsig.BinField.BinExt320.ofWords 0 1 0 0 0)
  let dx := c.b.add ((coordinate 171).up (by decide))
  let dy := c.c.add ((coordinate 172).up (by decide))
  let norm := (dx.mul (dx.add dy)).add (alpha.mul (dy.mul dy))
  let tail := (c.a.up (n := 44) (by decide)).add (y.mul norm)
  let top := (w.c.up (n := 44) (by decide)).add (y.mul tail)
  let mid := (w.b.up (n := 44) (by decide)).add (y.mul top)
  (w.a.up (n := 44) (by decide)).add (y.mul mid)

private def program (p l : Rows) : Limb 44 :=
  let g3 := gamma.mul (gamma.mul gamma)
  let w := (weight p 0 14).add ((g3.mul (weight l 20 10)).up (by decide))
  let c := (offset p 0 14).add ((g3.mul (offset l 20 10)).up (by decide))
  packed w c

def eval (p l : Rows) : (ι → E) → E := (program p l).val

theorem degree (p l : Rows) : Bounded 44 (eval p l) := (program p l).bound

/-- Placement and split from the banked receiver, including row holes. -/
def placed (n : Nat) (rs : PlacedRows) : Rows :=
  ⟨n, rs.flatMap termsOf, rs.flatMap constsOf, rs.length⟩

theorem placed_eq {n : Nat} {rs : PlacedRows} {r : Rows}
    (ok : BankedSpendReceiver.rowsOk r n rs = true) : r = placed n rs := by
  obtain ⟨⟨a,b,c,d⟩,_⟩ := BankedSpendReceiver.rows_match ok
  cases r
  simp_all only [placed]

def d12 := eval (placed 14 (products spend)) (placed 10 (linears spend))

theorem d12_degree : Bounded 44 d12 := degree _ _

/-- Reconstruct the evaluator from either the rows read by the banked
receiver or the product and linear split of the installed D12 circuit. -/
theorem pinned (c : TransparentHiding.Circuit) (ok : BankedSpendReceiver.pins c = true) :
    eval c.prod c.linear = d12 := by
  simp only [BankedSpendReceiver.pins, Bool.and_eq_true] at ok
  exact congr (congrArg eval (placed_eq ok.1.2)) (placed_eq ok.2)

theorem pinned_degree (c : TransparentHiding.Circuit) (ok : BankedSpendReceiver.pins c = true) :
    Bounded 44 (eval c.prod c.linear) := by
  rw [pinned c ok]
  exact d12_degree

/-- The circuit header fixes the statement prefix. The two systems of
rows are the ones the banked receiver compared with the D12 layout. -/
def receiver (c : TransparentHiding.Circuit) :=
  CycleRenewExpanded.recording (c.header.map UInt64.ofNat) d12

open CycleRenewMask (statement streams bankTerms bankValue replayRows accepted missed)

/-- The PCS check and the mask reduction are on the same segment as the
Step's starting state. Keep the actual six-word replay, same-table opening
and exceptional mask challenge visible to the caller. -/
theorem renew {A : Type} {u : Setup A} (c : TransparentHiding.Circuit)
    (pins : BankedSpendReceiver.pins c = true)
    (h : CycleRenew.Installed u (c.header.map UInt64.ofNat) true) (ext : u.Extraction (receiver c))
    {a : A} {kind : Kind} {count : CycleCounter.Counter} {b t : E}
    {pub ctx : List CycleCounter.Word} (len : pub.length = 37)
    (ok : u.accepted (receiver c) a (CycleRenew.expected pub ctx) kind count b t)
    (good : ¬ u.bad) (clean : ¬ u.lineBad (receiver c) b t) :
    kind = .step ∧ CycleCounter.value count = 1 ∧
    CycleRenew.Consumed (pub ++ ctx) ctx (pub ++ CycleRenew.zero4) ∧
    (∀ x y, ¬ Relation CycleRenew.step CycleRenew.ports (pub ++ CycleRenew.zero4) x y) ∧
    ∃ w, statement w = pub ∧
      CycleRenewPcs.accepts w (TransparentRun.extAt (F := Dsig.BinField.bin192) (streams w) 0 735) ∧
      CycleRenewLeaf.slot w CycleRenewMask.valueSlot =
        eval c.prod c.linear ((receiver c).point u.P.g w) ∧
      (replayRows w c.prod c.linear = true →
        ∀ table, Dsig.Spine.wordTrue table (bankTerms w) = bankValue w →
          accepted w c.prod c.linear table ∨ missed w table) := by
  obtain ⟨tag, size, spent, stop, w, _, _, _, pubEq, mask, _, pcs, held⟩ :=
    CycleRenewExpanded.renew (eval := d12) h ext len ok good clean
  exact ⟨tag, size, spent, stop, w, pubEq, pcs, by rw [pinned c pins]; exact held,
    mask.replay c.prod c.linear⟩

set_option exponentiation.threshold 321 in
/-- The expanded caller's two-cut bound for the D12 evaluator. -/
theorem line_count {A : Type} {u : Setup A} {header : List UInt64}
    (h : CycleRenew.Installed u header true) :
    failures A u.step u.join (leafDigest keccakP12) (stepDigest keccakP12) (joinDigest keccakP12)
      (u.keys (CycleRenewExpanded.recording header d12)) u.play .step one 2 Dsig.BinField.BinExt320.elems *
      2^320 ≤ 164 * (2^320)^2 :=
  CycleRenewExpanded.line_count h (d12_degree.le (by decide))

#assert_std_axioms degree placed_eq d12_degree pinned pinned_degree renew line_count

end PanZk.Zkvm.CycleRenewWeight
