import Dsig.Sidecar.Bits
import Dsig.Sidecar.Expr
import Dsig.Bls12381.SmulChain
import Dsig.Bls12381.Pairing

/-!
# `Dsig.Sidecar.Bls.Cert` — one row of a decoded key table, added to a running sum when included

`circuit` is one copy of the certificate circuit of the BLS aggregate proof, over BLS12-381's
base field `p`. The aggregate of one certificate is proved over a key table decoded once per
epoch (`Dsig.Sidecar.Bls.Key`: every table key decoded to an affine point of `G1`, its
coordinates at `Key.tableSlots`). A certificate's proof holds one copy per table row: copy `c`
reads row `c`'s point `(x, y)` at `tableSlots` and the row's public inclusion bit `b`, and carries
the running sum `(f, X, Y)`, read as `rep f X Y = (if f = 1 then O else (X, Y))`, from copy
`c - 1`: the sum in plus `(x, y)` is computed in all four cases of `Pt.add` (the sum in is `O`;
chord; tangent when the sum in is `(x, y)`; `O` when it is `-(x, y)`), chosen by committed one-hot
case bits (`f_in`, chord, tangent, cancel); the sum out is that sum when `b` is one and the sum in
when it is zero, each output equation multiplied by `b` or `1 - b`.

The copy does not check that `(x, y)` is on the curve or in `G1`: the epoch's key copy does, and
the two proofs hold the same table (`Dsig.Sidecar.Bls.TableLinked`, the sidecar's table pin).

`sum_step`: on every input on which `circuit` holds, the inclusion bit is a bit and the running
sum out is `gated b (sum in) (x, y)`. `certBatch_sound`: `n ≥ 1` stacked copies with every
copy's one pinned, chained from the identity, end at the aggregate of the included rows' points,
in order.

## Input slots (one row)

| slots | contents |
|---|---|
| `0` | the one |
| `1` | the inclusion bit `b` (public) |
| `2 .. 4` | the running sum in `(f, X, Y)` (`chainIns`) |
| `5 .. 7` | the running sum out (`chainOuts`) |
| `8`, `9` | the row's point `(x, y)` (`tableSlots`) |
| `10` | `x²` |
| `11 .. 21` | chord, tangent and cancel bits, denominator, numerator, slope, inverse, `x3`, `y3`, the sum `(u_X, u_Y)` before gating |

`inSize = 22`, a block of 32.
-/

namespace Dsig.Sidecar.Bls.Cert

open Dsig.Bls12381 Dsig.Sidecar Lean.Grind

set_option autoImplicit false

abbrev G := Gadget p

/-! ## Layout -/

/-- The inclusion bit. -/
def incl : Nat := 1
def fIn : Nat := 2
def xIn : Nat := 3
def yIn : Nat := 4
def fOut : Nat := 5
def xOut : Nat := 6
def yOut : Nat := 7
/-- The running sum in, `(f, X, Y)`. -/
def chainIns : List Nat := [fIn, xIn, yIn]
/-- The running sum out, `(f, X, Y)`. -/
def chainOuts : List Nat := [fOut, xOut, yOut]
def xS : Nat := 8
def yS : Nat := 9
/-- The row's point, in the order of the table's columns. -/
def tableSlots : List Nat := [xS, yS]
def xxS : Nat := 10
def cCh : Nat := 11
def cTg : Nat := 12
def cCn : Nat := 13
def dS : Nat := 14
def nS : Nat := 15
def lS : Nat := 16
def iS : Nat := 17
def x3S : Nat := 18
def y3S : Nat := 19
def uX : Nat := 20
def uY : Nat := 21
def inSize : Nat := 22
/-- The public bits: the inclusion bit. -/
def pubSlots : List Nat := [incl]

/-! ## Residuals -/

def v (s : Nat) : Ex := .var s

def sqRes : List Ex := [v xxS - v xS * v xS]

/-- The running sum: one-hot cases (`f_in`, chord, tangent, cancel), the shared slope, the sum
`U = (c_cancel, u_X, u_Y)` of the sum in and `P`, and the sum out: `U` when the row is included,
the sum in when not. -/
def sumRes : List Ex :=
  let x := v xS
  let y := v yS
  let X := v xIn
  let Y := v yIn
  let b := v incl
  [v fIn + v cCh + v cTg + v cCn - 1,
    v dS - v cCh * (x - X) - v cTg * (y + y),
    v nS - v cCh * (y - Y) - v cTg * (3 * v xxS),
    v lS * v dS - v nS,
    v dS * v iS - v cCh - v cTg,
    v x3S - (v lS * v lS - X - x),
    v y3S - (v lS * (X - v x3S) - Y),
    v cTg * (X - x), v cTg * (Y - y),
    v cCn * (X - x), v cCn * (Y + y),
    v uX - v fIn * x - v cCh * v x3S - v cTg * v x3S,
    v uY - v fIn * y - v cCh * v y3S - v cTg * v y3S,
    v fOut - b * v cCn - v fIn + b * v fIn,
    v xOut - b * v uX - X + b * X,
    v yOut - b * v uY - Y + b * Y]

/-- Every committed bit. -/
def bitSlots : List Nat := [incl, fIn, fOut, cCh, cTg, cCn]

def gadgets : List G := bitSlots.map Gadget.bool ++ [zeroGadget sqRes, zeroGadget sumRes]

/-- No selections. -/
def noBit (_ _ : Nat) : Nat := 0

/-- **The certificate copy circuit.** -/
def circuit : QCircuit p := compile noBit gadgets inSize (0, 0) pubSlots

/-! ## Reading a copy -/

/-- A running sum `(f, X, Y)`: the identity when `f = 1`. -/
def rep (f X Y : Fp) : Pt Fp := if f = 1 then .inf else .aff X Y

def chainIn (input : Nat → Fp) : Pt Fp := rep (input fIn) (input xIn) (input yIn)
def chainOut (input : Nat → Fp) : Pt Fp := rep (input fOut) (input xOut) (input yOut)
/-- The row's point. -/
def pt (input : Nat → Fp) : Pt Fp := .aff (input xS) (input yS)

/-- The value of a running sum out: the sum in plus `P` when the inclusion bit is one, the sum in
when it is zero. -/
def gated (b : Fp) (A P : Pt Fp) : Pt Fp := if b = 1 then Pt.add A P else A

/-! ## Soundness -/

section Sound

variable {input : Nat → Fp}

theorem ev_v (s : Nat) : Ex.ev input (v s) = input s := rfl
theorem ev_three : Ex.ev input (3 : Ex) = 3 := rfl

/-- The four cases of the running sum. -/
theorem onehot {a b c d : Fp} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hd : d = 0 ∨ d = 1) (h : a + b + c + d - 1 = 0) :
    (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
      (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> revert h <;> decide

theorem rep_zero (X Y : Fp) : rep 0 X Y = .aff X Y := by
  unfold rep; simp only [show ¬ ((0 : Fp) = 1) by decide, ↓reduceIte]
theorem rep_one (X Y : Fp) : rep 1 X Y = .inf := by simp [rep]

/-! ### The four cases of the running sum -/

section Cases

variable {fI cC cT cN x y X Y xx d n l i x3 y3 ux uy : Fp}

theorem case_inf (hf : fI = 1) (hc : cC = 0) (ht : cT = 0) (hn : cN = 0)
    (e12 : ux - fI * x - cC * x3 - cT * x3 = 0) (e13 : uy - fI * y - cC * y3 - cT * y3 = 0) :
    rep cN ux uy = Pt.add (rep fI X Y) (.aff x y) := by
  subst hf hc ht hn
  rw [rep_one, rep_zero, Pt.inf_add]
  congr 1 <;> grind

theorem case_chord (hf : fI = 0) (hc : cC = 1) (ht : cT = 0) (hn : cN = 0)
    (e2 : d - cC * (x - X) - cT * (y + y) = 0) (e3 : n - cC * (y - Y) - cT * (3 * xx) = 0)
    (e4 : l * d - n = 0) (e5 : d * i - cC - cT = 0) (e6 : x3 - (l * l - X - x) = 0)
    (e7 : y3 - (l * (X - x3) - Y) = 0)
    (e12 : ux - fI * x - cC * x3 - cT * x3 = 0) (e13 : uy - fI * y - cC * y3 - cT * y3 = 0) :
    rep cN ux uy = Pt.add (rep fI X Y) (.aff x y) := by
  subst hf hc ht hn
  have hd : d = x - X := by grind
  have hn : n = y - Y := by grind
  have hx : ux = x3 := by grind
  have hy : uy = y3 := by grind
  subst hd hn hx hy
  rw [rep_zero, rep_zero, Pt.chord_eq Fp.invLaw (i := i) (l := l) (x3 := ux) (y3 := uy)
    (by grind) (by grind) (by grind) (by grind)]

theorem case_tangent (hf : fI = 0) (hc : cC = 0) (ht : cT = 1) (hn : cN = 0)
    (e2 : d - cC * (x - X) - cT * (y + y) = 0) (e3 : n - cC * (y - Y) - cT * (3 * xx) = 0)
    (e4 : l * d - n = 0) (e5 : d * i - cC - cT = 0) (e6 : x3 - (l * l - X - x) = 0)
    (e7 : y3 - (l * (X - x3) - Y) = 0) (e8 : cT * (X - x) = 0) (e9 : cT * (Y - y) = 0)
    (e12 : ux - fI * x - cC * x3 - cT * x3 = 0) (e13 : uy - fI * y - cC * y3 - cT * y3 = 0)
    (hxx : xx = x * x) :
    rep cN ux uy = Pt.add (rep fI X Y) (.aff x y) := by
  subst hf hc ht hn hxx
  have hX : X = x := by grind
  have hY : Y = y := by grind
  subst hX hY
  have hd : d = Y + Y := by grind
  have hn : n = 3 * (X * X) := by grind
  have hx : ux = x3 := by grind
  have hy : uy = y3 := by grind
  subst hd hn hx hy
  rw [rep_zero, rep_zero, Pt.tangent_eq Fp.invLaw (i := i) (l := l) (x3 := ux) (y3 := uy)
    (by grind) (by grind) (by grind) (by grind)]

theorem case_cancel (hf : fI = 0) (hn : cN = 1) (e10 : cN * (X - x) = 0) (e11 : cN * (Y + y) = 0) :
    rep cN ux uy = Pt.add (rep fI X Y) (.aff x y) := by
  subst hf hn
  rw [rep_one, rep_zero, Pt.cancel_eq (by grind) (by grind)]

end Cases

theorem mem_bool {s : Nat} (h : s ∈ bitSlots) : Gadget.bool s ∈ gadgets := by
  simp only [gadgets, List.mem_append]; exact Or.inl (List.mem_map_of_mem h)
theorem mem_sq : (zeroGadget sqRes : G) ∈ gadgets := by
  simp only [gadgets, List.mem_append]; exact Or.inr (List.mem_cons_self ..)
theorem mem_sum : (zeroGadget sumRes : G) ∈ gadgets := by
  simp only [gadgets, List.mem_append]; exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem one_val : (1 : Fp).val = 1 := by decide

/-- **One row.** On every input on which `circuit` holds, the inclusion bit is a bit, and the
running sum goes out as it came in, plus the row's point `(x, y)` when the bit is one. -/
theorem sum_step (h : circuit.Holds input) :
    (input incl = 0 ∨ input incl = 1) ∧ chainOut input = gated (input incl) (chainIn input) (pt input) := by
  have mem : ∀ g, g ∈ gadgets → g.Sem noBit input := compile_sound noBit gadgets inSize _ _ input h
  have hbits : ∀ s ∈ bitSlots, input s = 0 ∨ input s = 1 := fun s hm =>
    Dsig.Sidecar.Prime.fin_idem p_prime (mem (.bool s) (mem_bool hm))
  have hxx : input xxS = input xS * input xS := by
    have z := zeroGadget_sound (mem _ mem_sq)
    simp only [sqRes, List.forall_mem_cons] at z
    have := z.1
    simp only [Ex.ev_sub, Ex.ev_mul, ev_v] at this
    grind
  have z := zeroGadget_sound (mem _ mem_sum)
  simp only [sumRes, List.forall_mem_cons] at z
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, o1, o2, o3, -⟩ := z
  simp only [Ex.ev_add, Ex.ev_sub, Ex.ev_mul, Ex.ev_one, ev_v, ev_three] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 o1 o2 o3
  have hU : rep (input cCn) (input uX) (input uY) = Pt.add (chainIn input) (pt input) := by
    rcases onehot (hbits fIn (by simp [bitSlots])) (hbits cCh (by simp [bitSlots]))
      (hbits cTg (by simp [bitSlots])) (hbits cCn (by simp [bitSlots])) e1 with
      ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact case_inf a b c d e12 e13
    · exact case_chord a b c d e2 e3 e4 e5 e6 e7 e12 e13
    · exact case_tangent a b c d e2 e3 e4 e5 e6 e7 e8 e9 e12 e13 hxx
    · exact case_cancel a d e10 e11
  have hb := hbits incl (by simp [bitSlots])
  refine ⟨hb, ?_⟩
  rcases hb with hb | hb <;> rw [hb] at o1 o2 o3
  · have f : input fOut = input fIn := by grind
    have x : input xOut = input xIn := by grind
    have y : input yOut = input yIn := by grind
    simp only [gated, hb, chainOut, chainIn, f, x, y]
    simp only [show ¬ ((0 : Fp) = 1) by decide, ↓reduceIte]
  · have f : input fOut = input cCn := by grind
    have x : input xOut = input uX := by grind
    have y : input yOut = input uY := by grind
    simp only [gated, hb, chainOut, f, x, y, ite_true]
    exact hU

/-- **The public slot is a bit** whenever the circuit holds, so the sidecar's linear claim pins
it (`Dsig.Sidecar.pinned_slot`). -/
theorem pubBits_bits (h : circuit.Holds input) : Bits input circuit.pubBits := by
  rw [show circuit.pubBits = pubSlots from compile_pubBits ..]
  intro s hs
  simp only [pubSlots, List.mem_singleton] at hs
  subst hs
  rcases (sum_step h).1 with e | e <;> rw [e]
  · simp
  · simp [one_val]

/-- Copy `c`'s block of a stacked input. -/
abbrev blk (input : Nat → Fp) (c : Nat) : Nat → Fp := sblock circuit circuit.lgStride c input

theorem aggregate_snoc (pks : List (Pt Fp)) (P : Pt Fp) :
    aggregate (pks ++ [P]) = Pt.add (aggregate pks) P := by
  simp [aggregate, List.foldl_append]

/-- The included rows of the first `m` copies, in order. -/
def includedRows (input : Nat → Fp) (m : Nat) : List Nat :=
  (List.range m).filter fun c => decide (blk input c incl = 1)

/-- **Soundness of a certificate's batch.** For `n ≥ 1` copies stacked in power-of-two blocks,
on an input on which the batch holds and

* every copy's slot `0` is one (`hones`: the sidecar's linear claim pins slot `0` of every
  block, `dsig-sidecar/src/sidecar.rs`),
* copy 0's running sum in is `(1, 0, 0)`, the identity (`hstart`), and copy `c`'s sum in is copy
  `c - 1`'s sum out for `1 ≤ c < n` (`hlink`): both the sidecar's chain pin
  (`Dsig.Sidecar.Succinct`, chained copies),

each up to that proof system's soundness error, the last copy's running sum out is the aggregate
of the points of the copies whose inclusion bit is one, in order. -/
theorem certBatch_sound (n : Nat) (hn : 0 < n) (h : (stack n circuit circuit.lgStride).Holds input)
    (hones : ∀ i, i < n → input (stackIdx (circuit.lgStride 0) i 0) = 1)
    (hstart : chainIns.map (blk input 0) = [1, 0, 0])
    (hlink : ∀ c, 1 ≤ c → c < n → chainIns.map (blk input c) = chainOuts.map (blk input (c - 1))) :
    aggregate ((includedRows input n).map fun c => pt (blk input c)) = chainOut (blk input (n - 1)) := by
  have hc : ∀ c, c < n → circuit.Holds (blk input c) := fun c hc =>
    (stack_holds n hn circuit circuit.lgStride (lgStride_spec circuit) input).1 ⟨h, hones⟩ c hc
  let T : Nat → Pt Fp := fun m => if m = 0 then .inf else chainOut (blk input (m - 1))
  have hin : ∀ m, m < n → chainIn (blk input m) = T m := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp only [chainIns, List.map_cons, List.map_nil, List.cons.injEq] at hstart
      obtain ⟨a, b, c, -⟩ := hstart
      simp only [chainIn, T, a, b, c, rep_one, ite_true]
    · have e := hlink m hm0 hm
      simp only [chainIns, chainOuts, List.map_cons, List.map_nil, List.cons.injEq] at e
      obtain ⟨a, b, c, -⟩ := e
      simp only [chainIn, chainOut, T, a, b, c, show m ≠ 0 by omega, ite_false]
  have claim : ∀ m, m ≤ n → aggregate ((includedRows input m).map fun c => pt (blk input c)) = T m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      obtain ⟨hb, hsum⟩ := sum_step (hc m (by omega))
      have hT : T (m + 1) = gated (blk input m incl) (T m) (pt (blk input m)) := by
        simp only [T, show m + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel]
        rw [hsum, hin m (by omega)]
      simp only [includedRows] at ih ⊢
      rw [List.range_succ, List.filter_append, List.map_append, hT, ← ih (by omega)]
      rcases hb with hb | hb
      · have h01 : ¬ (blk input m incl = 1) := by rw [hb]; decide
        simp [gated, h01]
      · simp [gated, hb, aggregate_snoc]
  rw [claim n (Nat.le_refl _)]
  simp only [T, show n ≠ 0 by omega, ite_false]

end Sound

/-! ## The artifact -/

/-- The bytes the prover loads (`dsig-v2/crates/dsig-sidecar/circuits/bls_cert.qcir`). -/
def artifact : ByteArray := encode circuit

#guard circuit.layers.map (fun l => (l.wires.length, l.checks.length)) == [(1, 23)]
#guard circuit.stride 0 == inSize
#guard circuit.lgStride 0 == 5
#guard circuit.pubBits == [1]
#guard decide circuit.WF
#guard artifact.size == 4108
#guard fnv1a64 artifact == 7611903311027590148

end Dsig.Sidecar.Bls.Cert
