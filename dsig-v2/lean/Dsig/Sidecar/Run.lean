import Dsig.Sidecar.Bits
import Dsig.Sidecar.Prime

/-!
# `Dsig.Sidecar.Run` — a compiled circuit's input vector, computed by running its gadgets in order

`Circuit.Holds` (`Dsig.Sidecar.QuadCircuit`) is a relation on a copy's input vector. A prover needs
the vector. A circuit compiled from gadgets (`Dsig.Sidecar.Compile`) carries the account of how it
is computed: a `prog` gadget's asserted registers are functions of its input slots (`Gadget.Sem`),
a `lin` gadget determines any slot whose coefficient `c` has `c * c = 1`, and the values no gadget
computes by field operations alone are fixed by a few *hint* kinds, each with the gadgets that
make its value unique:

* `Hint.inv`: `i = x ^ (q - 2)` for a slot `i` with `x * i = 1` (`inv_eq`: over a prime modulus the
  inverse is unique, and Fermat's little theorem makes it this power);
* `Hint.bits n`: the slots of `l` are bits `0 .. n - 1` of `v` when they hold bits and `v` is their
  packed value below `q` (`bits_eq`);
* `Hint.edX d i`: the `x` of a twisted Edwards point `(x, y)` from `y` and the parity of `x`, by
  RFC 8032 section 5.1.3's square root with `i * i = -1` (its uniqueness on Ed25519 is
  `Dsig.Sidecar.Ed25519Run.edX_eq`).

A `Step` writes slots: `prog ins ops outs` runs `ops` on the values of `ins` and writes register
`r` into slot `s` for every `(r, s) ∈ outs`; `lin cs dst c` writes the value of `dst` that makes
`Σ cs = 0`; `hint h ins outs` writes `h.run` of the values of `ins` into `outs`. `Step.Holds bit
input s` says what a step needs of a satisfying input `input` to reproduce it; for a step taken
from a gadget of the circuit it follows from `Gadget.Sem`, which `compile_sound` gives.

`runSteps_eq`: if every step holds of `input`, each step reads only slots known before it
(`stepsOk`, over a bit mask of known slots, with every selection bit known from the start) and
the starting vector agrees with `input` on the starting mask, then running the steps gives `input`
on every slot of `knownAfter`. So for every satisfying input, the steps run from its public slots
reproduce it, and a prover that knows the public slots has the whole input vector.

## Encoding (`QRN1`), beside the circuit's `QCR1`

Little-endian `u32`s and field elements of `feBytes q` bytes: `"QRN1" feBytes q inSize`, the
starting slots (`count slot*`, the values the caller supplies, slot `0` the one among them), then
`count` steps, each a kind word:

* `0 nIns ins* nOps op* nOuts (reg slot)*`, an op `0 i j` (add), `1 i j` (sub), `2 i j` (mul),
  `3 <fe>` (the constant), `4 slot i j` (register `i` if input slot `slot` is one, else `j`: the
  selection's bit `bit s k` resolved to its slot);
* `1 dst <fe c> nTerms (slot <fe>)*`: `dst := -(c * Σ coeff * slot)` over the terms other than `dst`;
* `2 kind nIns ins* nOuts outs*` with kind `0` (inverse), `1 n` (bits), `2 <fe d> <fe i> <fe e>`
  (Edwards `x`, `e = (q + 3) / 8`).
-/

namespace Dsig.Sidecar.Run

open Dsig.Curves.FieldProg

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {q : Nat} [NeZero q]

/-! ## Powers -/

/-- `x ^ e` in `Fin q`, by square-and-multiply on the value. -/
def fpow (x : Fin q) (e : Nat) : Fin q := Fin.ofNat q (Nat.powMod x.val e q)

theorem fpow_val (x : Fin q) (e : Nat) : (fpow x e).val = x.val ^ e % q := by
  simp [fpow, Fin.val_ofNat, Nat.powMod_def]

theorem fpow_add (x : Fin q) (a b : Nat) : fpow x a * fpow x b = fpow x (a + b) := by
  apply Fin.ext
  rw [Fin.val_mul, fpow_val, fpow_val, fpow_val, Nat.pow_add, Nat.mul_mod (x.val ^ a) (x.val ^ b) q]

theorem fpow_fpow (x : Fin q) (a b : Nat) : fpow (fpow x a) b = fpow x (a * b) := by
  apply Fin.ext
  rw [fpow_val, fpow_val, fpow_val, ← Nat.pow_mod, Nat.pow_mul]

theorem mul_fpow (x y : Fin q) (a : Nat) : fpow (x * y) a = fpow x a * fpow y a := by
  apply Fin.ext
  rw [Fin.val_mul, fpow_val, fpow_val, fpow_val, Fin.val_mul, ← Nat.pow_mod, Nat.mul_pow, Nat.mul_mod]

theorem fpow_one (x : Fin q) : fpow x 1 = x := by
  apply Fin.ext; rw [fpow_val, Nat.pow_one, Nat.mod_eq_of_lt x.isLt]

theorem fpow_two (x : Fin q) : fpow x 2 = x * x := by
  rw [show (2 : Nat) = 1 + 1 from rfl, ← fpow_add, fpow_one]

theorem fpow_zero_base (e : Nat) (he : 0 < e) : fpow (0 : Fin q) e = 0 := by
  apply Fin.ext
  rw [fpow_val, Fin.val_zero, Nat.zero_pow he, Nat.zero_mod]

theorem one_val_of_prime (hq : Prime.IsPrime q) : (1 : Fin q).val = 1 := by
  have e : (1 : Fin q) = Fin.ofNat q 1 := rfl
  rw [e, Fin.val_ofNat, Nat.mod_eq_of_lt (by have := hq.two_le; omega)]

/-- **Fermat's little theorem** in `Fin q`. -/
theorem fpow_fermat (hq : Prime.IsPrime q) {x : Fin q} (hx : x ≠ 0) : fpow x (q - 1) = 1 := by
  apply Fin.ext
  rw [fpow_val, one_val_of_prime hq]
  apply hq.fermat
  intro hd
  apply hx
  apply Fin.ext
  rw [Fin.val_zero]
  exact Nat.eq_zero_of_dvd_of_lt hd x.isLt

theorem fpow_inv (hq : Prime.IsPrime q) {x : Fin q} (hx : x ≠ 0) : x * fpow x (q - 2) = 1 := by
  have h2 := hq.two_le
  have e := fpow_add x 1 (q - 2)
  rw [fpow_one, show 1 + (q - 2) = q - 1 by omega, fpow_fermat hq hx] at e
  exact e

theorem zero_ne_one_of_prime (hq : Prime.IsPrime q) : (0 : Fin q) ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_zero, one_val_of_prime hq] at this
  omega

/-- **The inverse is unique**: over a prime modulus, `x * i = 1` gives `i = x ^ (q - 2)`. -/
theorem inv_eq (hq : Prime.IsPrime q) {x i : Fin q} (h : x * i = 1) : i = fpow x (q - 2) := by
  have hx : x ≠ 0 := by
    intro hz
    rw [hz, show (0 : Fin q) * i = 0 by grind] at h
    exact zero_ne_one_of_prime hq h
  have hf := fpow_inv hq hx
  calc i = i * (x * fpow x (q - 2)) := by rw [hf]; grind
    _ = (x * i) * fpow x (q - 2) := by grind
    _ = fpow x (q - 2) := by rw [h]; grind

/-! ## Hints -/

/-- RFC 8032 section 5.1.3's square root of `x²` for a twisted Edwards curve with `d`:
`a = (y² - 1) / (d y² + 1)`, `r = a ^ e` with `e = (q + 3) / 8`, and `r * i` (`i * i = -1`) when
`r * r ≠ a`. -/
def edRoot (d i : Nat) (y : Fin q) : Fin q :=
  let a := (y * y - 1) * fpow (Fin.ofNat q d * (y * y) + 1) (q - 2)
  let r := fpow a ((q + 3) / 8)
  if r * r = a then r else r * Fin.ofNat q i

/-- The root with the parity of `s`. -/
def edX (d i : Nat) (y s : Fin q) : Fin q :=
  if (edRoot d i y).val % 2 = s.val then edRoot d i y else -edRoot d i y

/-- What the prover computes, from the values it reads. -/
inductive Hint where
  /-- `[x] ↦ [x ^ (q - 2)]`. -/
  | inv
  /-- `[v] ↦` bits `0 .. n - 1` of `v`. -/
  | bits (n : Nat)
  /-- `[y, s] ↦ [edX d i y s]`. -/
  | edX (d i : Nat)
  deriving DecidableEq, Repr

def bitList (n : Nat) (v : Fin q) : List (Fin q) :=
  (List.range n).map fun t => if v.val.testBit t then 1 else 0

def Hint.run : Hint → List (Fin q) → List (Fin q)
  | .inv, [x] => [fpow x (q - 2)]
  | .bits n, [v] => bitList n v
  | .edX d i, [y, s] => [Run.edX d i y s]
  | _, _ => []

/-! ## Steps -/

inductive Step (q : Nat) where
  | prog (ins : List Nat) (ops : List FOp) (outs : List (Nat × Nat))
  | lin (cs : List (Nat × Fin q)) (dst : Nat) (c : Fin q)
  | hint (h : Hint) (ins outs : List Nat)

/-- The terms of a linear form on slots other than `dst`. -/
def others (cs : List (Nat × Fin q)) (dst : Nat) : List (Nat × Fin q) := cs.filter fun t => t.1 != dst

/-- Write the pairs `(slot, value)` in order. -/
def setAll (v : Nat → Fin q) : List (Nat × Fin q) → Nat → Fin q
  | [] => v
  | (i, x) :: ps => setAll (fun j => if j = i then x else v j) ps

def Step.exec (bit : Nat → Nat → Nat) (cur : Nat → Fin q) : Step q → Nat → Fin q
  | .prog ins ops outs =>
    let vs := evalProg (wOf bit cur) (ins.map cur) ops
    setAll cur (outs.map fun o => (o.2, vs.getD o.1 0))
  | .lin cs dst c => setAll cur [(dst, -(c * linSum cur (others cs dst)))]
  | .hint h ins outs => setAll cur (outs.zip (h.run (ins.map cur)))

def runSteps (bit : Nat → Nat → Nat) : List (Step q) → (Nat → Fin q) → Nat → Fin q
  | [], v => v
  | s :: ss, v => runSteps bit ss (s.exec bit v)

def Step.reads : Step q → List Nat
  | .prog ins _ _ => ins
  | .lin cs dst _ => (others cs dst).map (·.1)
  | .hint _ ins _ => ins

def Step.dsts : Step q → List Nat
  | .prog _ _ outs => outs.map (·.2)
  | .lin _ dst _ => [dst]
  | .hint _ _ outs => outs

/-- What a step needs of the input it is to reproduce. -/
def Step.Holds (bit : Nat → Nat → Nat) (input : Nat → Fin q) : Step q → Prop
  | .prog ins ops outs => ∀ o ∈ outs, (evalProg (wOf bit input) (ins.map input) ops).getD o.1 0 = input o.2
  | .lin cs dst c => linSum input cs = 0 ∧ cs.filter (fun t => t.1 == dst) = [(dst, c)] ∧ c * c = 1
  | .hint h ins outs => outs.map input = h.run (ins.map input)

/-! ## Known slots, as a bit mask -/

def insAll (K : Nat) (l : List Nat) : Nat := l.foldl (fun m i => m ||| 2 ^ i) K

def stepsOk : Nat → List (Step q) → Bool
  | _, [] => true
  | K, s :: ss => s.reads.all (K.testBit ·) && stepsOk (insAll K s.dsts) ss

def knownAfter : Nat → List (Step q) → Nat
  | K, [] => K
  | K, s :: ss => knownAfter (insAll K s.dsts) ss

theorem testBit_insAll : ∀ (l : List Nat) (K i : Nat), (insAll K l).testBit i = (K.testBit i || l.contains i)
  | [], K, i => by simp [insAll]
  | j :: l, K, i => by
    simp only [insAll, List.foldl_cons] at *
    rw [show List.foldl (fun m i => m ||| 2 ^ i) (K ||| 2 ^ j) l = insAll (K ||| 2 ^ j) l from rfl,
      testBit_insAll l, Nat.testBit_or, Nat.testBit_two_pow]
    simp only [List.contains_cons]
    by_cases h : j = i
    · subst h; simp
    · have e : (i == j) = false := beq_false_of_ne (Ne.symm h)
      simp [e, h]

theorem insAll_mono (l : List Nat) (K i : Nat) (h : K.testBit i) : (insAll K l).testBit i := by
  rw [testBit_insAll]; simp [h]

/-! ## Running reproduces the input -/

section Run

variable (bit : Nat → Nat → Nat) (input : Nat → Fin q)

theorem setAll_eq : ∀ (ps : List (Nat × Fin q)) (v : Nat → Fin q) (K : Nat → Prop),
    (∀ pr ∈ ps, pr.2 = input pr.1) → (∀ i, K i → v i = input i) →
    ∀ i, (K i ∨ i ∈ ps.map (·.1)) → setAll v ps i = input i
  | [], _, _, _, hv, i, hi => by simp at hi; exact hv i hi
  | (j, x) :: ps, v, K, hps, hv, i, hi => by
    simp only [setAll]
    refine setAll_eq ps _ (fun i => K i ∨ i = j) (fun pr hp => hps pr (List.mem_cons_of_mem _ hp)) ?_ i ?_
    · intro i hi
      by_cases e : i = j
      · subst e; simp only [ite_true]; exact hps (i, x) (List.mem_cons_self ..)
      · simp only [e, ite_false]; exact hv i (hi.resolve_right e)
    · simp only [List.map_cons, List.mem_cons] at hi
      rcases hi with h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h

theorem linSum_split (dst : Nat) (v : Nat → Fin q) : ∀ cs : List (Nat × Fin q),
    linSum v cs = linSum v (cs.filter fun t => t.1 == dst) + linSum v (others cs dst)
  | [] => by simp [linSum, others]
  | (s, c) :: cs => by
    have ih := linSum_split dst v cs
    by_cases h : s = dst
    · subst h
      have e1 : ((s, c) :: cs).filter (fun t => t.1 == s) = (s, c) :: cs.filter (fun t => t.1 == s) := by
        simp
      have e2 : others ((s, c) :: cs) s = others cs s := by simp [others]
      rw [e1, e2]; simp only [linSum]; rw [ih]; grind
    · have e1 : ((s, c) :: cs).filter (fun t => t.1 == dst) = cs.filter (fun t => t.1 == dst) := by
        simp [h]
      have e2 : others ((s, c) :: cs) dst = (s, c) :: others cs dst := by simp [others, h]
      rw [e1, e2]; simp only [linSum]; rw [ih]; grind

theorem linSum_congr (v w : Nat → Fin q) : ∀ cs : List (Nat × Fin q),
    (∀ t ∈ cs, v t.1 = w t.1) → linSum v cs = linSum w cs
  | [] => fun _ => rfl
  | t :: cs => fun h => by
    simp only [linSum]
    rw [h t (List.mem_cons_self ..), linSum_congr v w cs fun t ht => h t (List.mem_cons_of_mem _ ht)]

theorem wOf_congr {v w : Nat → Fin q} (h : ∀ s k, k < 64 → v (bit s k) = w (bit s k)) :
    wOf bit v = wOf bit w := by
  funext s
  unfold wOf
  congr 2
  apply List.map_congr_left
  intro k hk
  rw [h s k (List.mem_range.1 hk)]

theorem zip_map_eq : ∀ (l : List Nat) (xs : List (Fin q)), l.map input = xs →
    (∀ pr ∈ l.zip xs, pr.2 = input pr.1) ∧ (l.zip xs).map (·.1) = l
  | [], _, _ => by simp
  | a :: l, xs, h => by
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨ih1, ih2⟩ := zip_map_eq l xs h.2
      refine ⟨?_, by simp [ih2]⟩
      intro pr hp
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact h.1.symm
      · exact ih1 pr hp

/-- **One step**: run on a vector that agrees with `input` on the known slots `K`, a step that
holds and reads only known slots gives a vector that agrees with `input` on `K` and its writes. -/
theorem exec_eq (s : Step q) (hs : s.Holds bit input) (K : Nat)
    (hread : ∀ i ∈ s.reads, K.testBit i) (hsel : ∀ a k, k < 64 → K.testBit (bit a k))
    (cur : Nat → Fin q) (hcur : ∀ i, K.testBit i → cur i = input i) :
    ∀ i, (insAll K s.dsts).testBit i → s.exec bit cur i = input i := by
  intro i hi
  rw [testBit_insAll] at hi
  have hi' : K.testBit i ∨ i ∈ s.dsts := by simpa using hi
  cases s with
  | prog ins ops outs =>
    have hw : wOf bit cur = wOf bit input := wOf_congr bit fun a k hk => hcur _ (hsel a k hk)
    have hin : ins.map cur = ins.map input := List.map_congr_left fun j hj => hcur j (hread j hj)
    simp only [Step.exec, hw, hin]
    refine setAll_eq input _ cur (fun i => K.testBit i) ?_ hcur i ?_
    · intro pr hp
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
      exact hs o ho
    · simpa [Step.dsts, List.map_map] using hi'
  | lin cs dst c =>
    obtain ⟨h0, hf, hc⟩ := hs
    simp only [Step.exec]
    refine setAll_eq input _ cur (fun i => K.testBit i) ?_ hcur i ?_
    · intro pr hp
      simp only [List.mem_singleton] at hp
      subst hp
      have e := linSum_split dst input cs
      rw [hf, h0] at e
      simp only [linSum] at e
      have hr : linSum cur (others cs dst) = linSum input (others cs dst) :=
        linSum_congr cur input _ fun t ht => hcur t.1 (hread t.1 (List.mem_map_of_mem ht))
      simp only [hr]
      grind
    · simpa [Step.dsts] using hi'
  | hint h ins outs =>
    have hin : ins.map cur = ins.map input := List.map_congr_left fun j hj => hcur j (hread j hj)
    simp only [Step.exec, hin]
    obtain ⟨hz1, hz2⟩ := zip_map_eq input outs _ hs
    refine setAll_eq input _ cur (fun i => K.testBit i) hz1 hcur i ?_
    rw [hz2]; simpa [Step.dsts] using hi'

/-- **Running the steps reproduces the input.** If every step holds of `input`, the steps read
only known slots (`stepsOk` from `K`), every selection bit is known from the start, and the
starting vector agrees with `input` on `K`, the run agrees with `input` on every slot of
`knownAfter K ss`. -/
theorem runSteps_eq : ∀ (ss : List (Step q)) (K : Nat) (cur : Nat → Fin q),
    (∀ s ∈ ss, s.Holds bit input) → stepsOk K ss = true →
    (∀ a k, k < 64 → K.testBit (bit a k)) → (∀ i, K.testBit i → cur i = input i) →
    ∀ i, (knownAfter K ss).testBit i → runSteps bit ss cur i = input i
  | [], _, _, _, _, _, hcur => fun i hi => hcur i hi
  | s :: ss, K, cur, hh, hok, hsel, hcur => by
    simp only [stepsOk, Bool.and_eq_true, List.all_eq_true] at hok
    simp only [runSteps, knownAfter]
    exact runSteps_eq ss (insAll K s.dsts) (s.exec bit cur) (fun t ht => hh t (List.mem_cons_of_mem _ ht))
      hok.2 (fun a k hk => insAll_mono _ _ _ (hsel a k hk))
      (exec_eq bit input s (hh s (List.mem_cons_self ..)) K (fun i hi => hok.1 i hi) hsel cur hcur)

end Run

/-! ## The steps of gadgets -/

section Gadgets

variable {bit : Nat → Nat → Nat} {input : Nat → Fin q}

/-- A program gadget's step holds whenever the gadget does and its selection bits are bits. -/
theorem prog_holds {ins : List Nat} {ops : List FOp} {eqs : List (Nat × Nat)} {zeros : List Nat}
    (hg : (Gadget.prog ins ops eqs zeros).Sem bit input) (hsel : SelBool bit input ops) :
    (Step.prog ins ops eqs).Holds bit input :=
  (hg hsel).1

/-- A linear gadget determines a slot whose coefficient `c` has `c * c = 1`, occurring once. -/
theorem lin_holds {cs : List (Nat × Fin q)} (hg : (Gadget.lin cs).Sem bit input) {dst : Nat} {c : Fin q}
    (hf : cs.filter (fun t => t.1 == dst) = [(dst, c)]) (hc : c * c = 1) :
    (Step.lin cs dst c).Holds bit input :=
  ⟨hg, hf, hc⟩

/-- The inverse of `X * inv - 1 = 0` as a program on `[x, i]` asserting register `r` zero. -/
theorem inv_holds (hq : Prime.IsPrime q) {x i : Nat} (h : input x * input i = 1) :
    (Step.hint (q := q) .inv [x] [i]).Holds bit input := by
  simp only [Step.Holds, List.map_cons, List.map_nil, Hint.run, List.cons.injEq, and_true]
  exact inv_eq hq h

theorem bitList_eq (hq : Prime.IsPrime q) {l : List Nat} (hb : Bits input l) {v : Fin q}
    (hv : v.val = bitsVal input l) : l.map input = bitList l.length v := by
  apply List.ext_getElem (by simp [bitList])
  intro t h1 h2
  have hlt : t < l.length := by simpa using h1
  simp only [List.getElem_map, bitList, List.getElem_range]
  have ht := bitsVal_testBit hb t hlt
  rw [← hv] at ht
  rw [ht]
  have hl : l.getD t 0 = l[t] := by simp [List.getD_eq_getElem?_getD, hlt]
  rw [hl]
  have h01 := hb l[t] (List.getElem_mem _)
  by_cases e : (input l[t]).val = 1
  · simp only [e, decide_true, ite_true]
    exact Fin.ext (by rw [e, one_val_of_prime hq])
  · simp only [e, decide_false, Bool.false_eq_true, ite_false]
    exact Fin.ext (by rw [Fin.val_zero]; omega)

/-- **Bits of a packed value**: slots `l` holding bits whose packed value is `v`'s are `v`'s bits. -/
theorem bits_holds (hq : Prime.IsPrime q) {l : List Nat} {v : Nat} (hb : Bits input l)
    (hv : (input v).val = bitsVal input l) :
    (Step.hint (q := q) (.bits l.length) [v] l).Holds bit input := by
  simp only [Step.Holds, List.map_cons, List.map_nil, Hint.run]
  exact bitList_eq hq hb hv

end Gadgets

/-! ## Encoding -/

def putFe (b : ByteArray) (x : Fin q) : ByteArray := putLE b (feBytes q) x.val

def putList (b : ByteArray) (l : List Nat) : ByteArray := l.foldl putU32 (putU32 b l.length)

def putOp (bit : Nat → Nat → Nat) (b : ByteArray) : FOp → ByteArray
  | .add i j => putU32 (putU32 (putU32 b 0) i) j
  | .sub i j => putU32 (putU32 (putU32 b 1) i) j
  | .mul i j => putU32 (putU32 (putU32 b 2) i) j
  | .const c => putFe (putU32 b 3) (Fin.ofNat q c)
  | .sel s k i j => putU32 (putU32 (putU32 (putU32 b 4) (bit s k)) i) j

def putHint (b : ByteArray) : Hint → ByteArray
  | .inv => putU32 b 0
  | .bits n => putU32 (putU32 b 1) n
  | .edX d i => putFe (putFe (putFe (putU32 b 2) (Fin.ofNat q d)) (Fin.ofNat q i)) (Fin.ofNat q ((q + 3) / 8))

def putStep (bit : Nat → Nat → Nat) (b : ByteArray) : Step q → ByteArray
  | .prog ins ops outs =>
    let b := putList (putU32 b 0) ins
    let b := ops.foldl (putOp (q := q) bit) (putU32 b ops.length)
    outs.foldl (fun b o => putU32 (putU32 b o.1) o.2) (putU32 b outs.length)
  | .lin cs dst c =>
    let rest := others cs dst
    rest.foldl (fun b t => putFe (putU32 b t.1) t.2) (putU32 (putFe (putU32 (putU32 b 1) dst) c) rest.length)
  | .hint h ins outs => putList (putList (putHint (q := q) (putU32 b 2) h) ins) outs

/-- The `QRN1` bytes of a run order with starting slots `start`. -/
def encode (bit : Nat → Nat → Nat) (inSize : Nat) (start : List Nat) (ss : List (Step q)) : ByteArray :=
  let b := putU32 (putLE (putU32 ("QRN1".toUTF8) (feBytes q)) (feBytes q) q) inSize
  ss.foldl (putStep bit) (putU32 (putList b start) ss.length)

end Dsig.Sidecar.Run
