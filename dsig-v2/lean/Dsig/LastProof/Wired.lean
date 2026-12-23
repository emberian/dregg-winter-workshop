-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.LastProof.Cells
import Dsig.LastProof.K192Row
import Dsig.LastProof.Gate
import Dsig.Piop.TwistSharedRed

/-!
# `Dsig.LastProof.Wired` — the table of the last proof: rows that read their operands by address

One table `T` of `2^(11 + k)` cells: `2^k` rows of 32 blocks of 64 cells, cell `u` of block `b` of row `r` at `b + 32 u + 2048 r`. A block is
a word of `GF2_64` by its digits read modulo two, and the word's **address** is `b + 32 r`. Three blocks in a row from an address are a value of
`K192` (`memValue`).

    blocks  0 .. 2     the row's value `V`                           27         a constant word `κ`           (fixed)
            3 .. 5     three quotients                               28 .. 30   four addresses, one-hot by    (fixed)
            6 .. 23    the carries of the three identities,                     pairs of bits
                       three digits of base five each                31         cells 0, 1, 2: `sv`, `cp`,    (fixed)
           24, 25      a fourth digit of the carries at places                  `cm`
                       32 .. 95 of the second and third identity

Blocks 27 to 31 are not the prover's: they are the **wiring**, committed once for a circuit (`FixedIs`), and say of each row which four
addresses it reads and how. With `R_t` the value at address `t` of the row (`Gate.addr`), a row says, in `K192` (`RowHolds`),

    [sv] V = R_0 R_1 + κ + R_2 + R_3                                           (neither `cp` nor `cm`)
    [sv] V = R_0 R_1 + (κ + w_1, w_2, w_3)        `w_t` the first word of `R_t`   (`cp`: three words copied into a value)
    [sv] V = R_0 R_1 + (κ + w_2 + w_3, 0, 0)                                    (`cm`: two words compared)

by the three identities of `Dsig.LastProof.K192Row` at the point `β`. Four sum-checks:

* **cells** (`Dsig.LastProof.Cells`): every cell is a digit below five;
* **rows**: `Σ_r eq(ρ, r) rowDefectW(r) = 0`, where the row's reads enter as the functions `rd t i` of the row, not as cells;
* **reads**: the values the rows' check ended on for the twelve `rd t i` at its point `r` are `Σ_s wfun_t(r, s) mem_i(s)`, the words at
  the addresses the wiring names: one sum over addresses, the twelve by powers of `μ`;
* **wires**: the four `wfun_t(r, s)` at the reads' point `s` are `Σ_r' eq(r, r') Π_c eC_{t,c}(r')`, each factor linear in the one-hot cells
  of a pair of address bits, the four by powers of `ν`.

Every last claim is a linear function of `T`, and one opening answers their combination by powers of `γ` (`truths`).

`accepted_wired`: when the checks pass and the opening is true of `T`, every row holds and the public rows hold the public values, or the
coins fell in one of eleven cases, each counted by the theorem named beside it.
-/

namespace Dsig.LastProof

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.Twist.Shared Dsig.BinField Dsig.Crypto.DovetailBitLift
open CommRingOps LawfulCommRing

section Wired

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-! ## Cells, blocks and the memory -/

/-- Cell `u` of block `b` of row `r`. -/
def cellAt (r b u : Nat) : Nat := b + 32 * u + 2048 * r

/-- The digits of a block. -/
def blockDigits (T : Nat → E) (r b : Nat) : List Nat := (List.range 64).map fun u => dig (T (cellAt r b u))

/-- A block read at `β`. -/
def blockAt (T : Nat → E) (β : E) (r b : Nat) : E := sumTo (fun u => mul (ringPow β u) (T (cellAt r b u))) 64

/-- The word at an address: the block's digits modulo two. -/
def memWord (T : Nat → E) (a : Nat) : GF2_64 := limbOf (blockDigits T (a / 32) (a % 32))

/-- The block `i` after an address, read at `β`; zero past the row's last block. -/
def memAt (T : Nat → E) (β : E) (i : Nat) (s : Nat) : E := if s % 32 + i < 32 then blockAt T β (s / 32) (s % 32 + i) else zero

def bitE (b : Bool) : E := if b then one else zero

/-- The one-hot cell `j` of pair `c` of the bits of address slot `t`. -/
def hotCell (r t c j : Nat) : Nat := cellAt r (28 + (12 * t + c) / 16) (4 * ((12 * t + c) % 16) + j)

/-- The fixed blocks of `T` are the wiring `G`. -/
structure FixedIs (T : Nat → E) (G : Nat → Gate) (k nch : Nat) : Prop where
  kappa : ∀ r u, r < 2 ^ k → u < 64 → T (cellAt r 27 u) = bitE ((G r).kappa.testBit u)
  hot : ∀ r t c j, r < 2 ^ k → t < 4 → c < nch → j < 4 → T (hotCell r t c j) = bitE (decide ((G r).addr t / 4 ^ c % 4 = j))
  sv : ∀ r, r < 2 ^ k → T (cellAt r 31 0) = bitE (G r).sv
  cp : ∀ r, r < 2 ^ k → T (cellAt r 31 1) = bitE (G r).cp
  cm : ∀ r, r < 2 ^ k → T (cellAt r 31 2) = bitE (G r).cm

/-! ## A row at `β` -/

/-- `x_0 + β^128 x_1 + β^256 x_2`. -/
def comb3 (β : E) (x : Nat → E) : E := add (x 0) (add (mul (ringPow β 128) (x 1)) (mul (ringPow β 256) (x 2)))

/-- The three words of a product, by `1`, `β^128`, `β^256`. -/
def bilE (β : E) (a b : Nat → E) : E :=
  comb3 β fun
    | 0 => add (add (mul (a 0) (b 0)) (mul (a 1) (b 2))) (mul (a 2) (b 1))
    | 1 => add (add (add (add (mul (a 0) (b 1)) (mul (a 1) (b 0))) (mul (a 1) (b 2))) (mul (a 2) (b 1))) (mul (a 2) (b 2))
    | _ => add (add (add (mul (a 0) (b 2)) (mul (a 1) (b 1))) (mul (a 2) (b 0))) (mul (a 2) (b 2))

/-- The row's equation from the values it is of: the four reads' words, the quotients, the constant, the three selectors, the value and
twice the carries; `m` the modulus at `β`. -/
def rowForm (β m : E) (a b c d : Nat → E) (q kap sv cp cm v h : E) : E :=
  sub (add (add (add (add (add (bilE β a b) (mul m q)) kap)
        (mul (sub (sub one cp) cm) (add (comb3 β c) (comb3 β d))))
        (mul cp (add (b 0) (add (mul (ringPow β 128) (c 0)) (mul (ringPow β 256) (d 0))))))
        (mul cm (add (c 0) (d 0))))
    (add (mul sv v) h)

/-- Word `i` of what slot `t` of row `r` reads, at `β`. -/
def rd (T : Nat → E) (G : Nat → Gate) (β : E) (t i r : Nat) : E := memAt T β i ((G r).addr t)

def valE (T : Nat → E) (β : E) (r : Nat) : E := comb3 β fun e => blockAt T β r e
def quotE (T : Nat → E) (β : E) (r : Nat) : E := comb3 β fun e => blockAt T β r (3 + e)

/-- Twice the carries of identity `e`, at `β`: three digits at every place, and a fourth at places 32 to 95 of the second and third. -/
def carryE (T : Nat → E) (β : E) (r e : Nat) : E :=
  add (sumTo (fun j => mul (natToRing (2 * 5 ^ j))
      (add (blockAt T β r (6 + 6 * e + 2 * j)) (mul (ringPow β 64) (blockAt T β r (6 + 6 * e + 2 * j + 1))))) 3)
    (if e = 0 then zero else mul (mul (natToRing 250) (ringPow β 32)) (blockAt T β r (23 + e)))

def carriesE (T : Nat → E) (β : E) (r : Nat) : E := comb3 β fun e => carryE T β r e

def kapE (T : Nat → E) (β : E) (r : Nat) : E := blockAt T β r 27
def svE (T : Nat → E) (r : Nat) : E := T (cellAt r 31 0)
def cpE (T : Nat → E) (r : Nat) : E := T (cellAt r 31 1)
def cmE (T : Nat → E) (r : Nat) : E := T (cellAt r 31 2)

/-- The modulus `X^64 + X^4 + X^3 + X + 1` at `β`. -/
def m64E (β : E) : E := evN β (modN GF64.m64)

/-- The defect of row `r` at `β`. -/
def rowDefectW (T : Nat → E) (G : Nat → Gate) (β : E) (r : Nat) : E :=
  rowForm β (m64E β) (fun i => rd T G β 0 i r) (fun i => rd T G β 1 i r) (fun i => rd T G β 2 i r) (fun i => rd T G β 3 i r)
    (quotE T β r) (kapE T β r) (svE T r) (cpE T r) (cmE T r) (valE T β r) (carriesE T β r)

/-! ## The reads and the wires -/

/-- `eq(r, ·)` summed over the rows whose slot `t` reads address `s`. -/
def wfun (G : Nat → Gate) (k : Nat) (rstar : List E) (t s : Nat) : E :=
  sumTo (fun r => if (G r).addr t = s then eqTab rstar r else zero) (2 ^ k)

/-- `eq` of the pair `c` of coordinates of `s` at the number `j < 4`; a coordinate `s` does not have is zero. -/
def chunkW (s : List E) (c j : Nat) : E :=
  mul (if j % 2 = 1 then s.getD (2 * c) zero else sub one (s.getD (2 * c) zero))
    (if j / 2 = 1 then s.getD (2 * c + 1) zero else sub one (s.getD (2 * c + 1) zero))

/-- `eq` of pair `c` of the coordinates of `s` at the pair of bits of the address slot `t` of row `r` reads, from the one-hot cells. -/
def eC (T : Nat → E) (s : List E) (t c r : Nat) : E := sumTo (fun j => mul (chunkW s c j) (T (hotCell r t c j))) 4

/-- A product of the values `f 0 .. f (n - 1)`. -/
def prodTo (f : Nat → E) : Nat → E
  | 0 => one
  | n + 1 => mul (prodTo f n) (f n)

/-! ## The public rows -/

/-- The sixteen public values, by `eq(ξ, ·)`, at `β`. -/
def pubE (β : E) (ξ : List E) (pub : Nat → Limbs) : E := sumTo (fun j => mul (eqTab ξ j) (evN β (kron (pub j).get))) 16

/-- Rows 16 to 31 of the table, by `eq(ξ, ·)`, at `β`. -/
def pubRowsE (T : Nat → E) (β : E) (ξ : List E) : E := sumTo (fun j => mul (eqTab ξ j) (valE T β (16 + j))) 16

/-! ## What the verifier checks -/

/-- The coins, in the order they are drawn, but for the opening's own. -/
structure CoinsW (E : Type) where
  zeta : List E
  beta : E
  tau : List E
  z : List E
  xi : List E
  rho : List E
  r : List E
  mu : E
  s : List E
  nu : E
  r2 : List E
  gamma : E

/-- What the prover sends beside the commitment. -/
structure SentW (E : Type) where
  cells : List E → UniPoly E
  rows : List E → UniPoly E
  reads : List E → UniPoly E
  wires : List E → UniPoly E
  /-- The table at the random point drawn on the commitment, and at `z`. -/
  ood : E
  t : E
  /-- At the rows' point: word `i` of what slot `t` reads; the value, the quotients, twice the carries, the constant and the selectors. -/
  rd : Nat → Nat → E
  v : E
  q : E
  h : E
  kap : E
  sv : E
  cp : E
  cm : E
  /-- At the reads' point: `wfun` of each slot, and the three words from an address. -/
  w : Nat → E
  m : Nat → E
  /-- At the wires' point: each factor of each slot. -/
  e : Nat → Nat → E

/-- The values, in the order they are combined. -/
def valuesW (nch : Nat) (pub : Nat → Limbs) (c : CoinsW E) (p : SentW E) : List E :=
  [p.ood, p.t, p.v, p.q, p.h, p.kap, p.sv, p.cp, p.cm, p.m 0, p.m 1, p.m 2] ++
    ((List.range (4 * nch)).map fun i => p.e (i / nch) (i % nch)) ++ [pubE c.beta c.xi pub]

/-- The linear functions of the table they are said to be. -/
def truthsW (nch : Nat) (T : Nat → E) (c : CoinsW E) : List E :=
  [mle T c.zeta, mle T c.z, mle (valE T c.beta) c.r, mle (quotE T c.beta) c.r, mle (carriesE T c.beta) c.r, mle (kapE T c.beta) c.r,
    mle (svE T) c.r, mle (cpE T) c.r, mle (cmE T) c.r, mle (memAt T c.beta 0) c.s, mle (memAt T c.beta 1) c.s, mle (memAt T c.beta 2) c.s] ++
    ((List.range (4 * nch)).map fun i => mle (eC T c.s (i / nch) (i % nch)) c.r2) ++ [pubRowsE T c.beta c.xi]

/-- What the verifier checks of a proof over a table of `2^k` rows whose addresses have `nch` pairs of bits, its opening taken as true of
`T`. -/
structure AcceptsW (k nch : Nat) (pub : Nat → Limbs) (T : Nat → E) (c : CoinsW E) (p : SentW E) : Prop where
  cells : scRun p.cells (fun _ => 6) [] zero c.z = some (mul (mle (eqTab c.tau) c.z) (z5 p.t))
  rows : scRun p.rows (fun _ => 3) [] zero c.r = some (mul (mle (eqTab c.rho) c.r)
    (rowForm c.beta (m64E c.beta) (p.rd 0) (p.rd 1) (p.rd 2) (p.rd 3) p.q p.kap p.sv p.cp p.cm p.v p.h))
  reads : scRun p.reads (fun _ => 2) [] (combine c.mu ((List.range 12).map fun j => p.rd (j / 3) (j % 3))) c.s =
    some (combine c.mu ((List.range 12).map fun j => mul (p.w (j / 3)) (p.m (j % 3))))
  wires : scRun p.wires (fun _ => nch + 1) [] (combine c.nu ((List.range 4).map p.w)) c.r2 =
    some (mul (mle (eqTab c.r) c.r2) (combine c.nu ((List.range 4).map fun t => prodTo (p.e t) nch)))
  opened : combine c.gamma (valuesW nch pub c p) = combine c.gamma (truthsW nch T c)

/-- What an accepted proof is of. -/
def Wired (k : Nat) (G : Nat → Gate) (pub : Nat → Limbs) (T : Nat → E) : Prop :=
  (∀ r, r < 2 ^ k → RowHolds (memWord T) (G r) r) ∧ ∀ j, j < 16 → memValue (memWord T) (32 * (16 + j)) = valueOf (pub j)

/-- The true values of the reads at the rows' point, in the order they are combined. -/
def readTruths (T : Nat → E) (G : Nat → Gate) (c : CoinsW E) : List E :=
  (List.range 12).map fun j => mle (rd T G c.beta (j / 3) (j % 3)) c.r

/-- The true `wfun` of each slot at the reads' point. -/
def wireTruths (G : Nat → Gate) (k : Nat) (c : CoinsW E) : List E := (List.range 4).map fun t => mle (wfun G k c.r t) c.s

/-- The summand of the reads' check: slot `t`, word `i`, by `μ^(3 t + i)`. -/
def readTerms (T : Nat → E) (G : Nat → Gate) (k : Nat) (c : CoinsW E) : List (Term E) :=
  (List.range 12).map fun j => (ringPow c.mu j, [.full (wfun G k c.r (j / 3)), .full (memAt T c.beta (j % 3))])

/-- The summand of the wires' check: slot `t` by `ν^t`. -/
def wireTerms (nch : Nat) (T : Nat → E) (c : CoinsW E) : List (Term E) :=
  (List.range 4).map fun t => (ringPow c.nu t, .full (eqTab c.r) :: (List.range nch).map fun ch => .full (eC T c.s t ch))

/-- The public rows and the public values differ at `β`, by row. -/
def pubDefect (T : Nat → E) (β : E) (pub : Nat → Limbs) (j : Nat) : E := sub (valE T β (16 + j)) (evN β (kron (pub j).get))

/-! ## The counts

Each theorem bounds the share of one coin's values at which a false statement passes one check. `rowTermsW` is the summand of the rows'
check as terms. -/

/-- The summand of a row's check over any tables: `e` by the row's equation, as products of at most three tables. `p1` and `p2` are
`β^128` and `β^256`, `m` the modulus at `β`. -/
def rowTermsOf (p1 p2 m : E) (e : Nat → E) (a b c d : Nat → Nat → E) (q kap sv cp cm v h : Nat → E) : List (Term E) :=
  [(one, [.full e, .full (a 0), .full (b 0)]), (one, [.full e, .full (a 1), .full (b 2)]), (one, [.full e, .full (a 2), .full (b 1)]),
   (p1, [.full e, .full (a 0), .full (b 1)]), (p1, [.full e, .full (a 1), .full (b 0)]), (p1, [.full e, .full (a 1), .full (b 2)]),
   (p1, [.full e, .full (a 2), .full (b 1)]), (p1, [.full e, .full (a 2), .full (b 2)]),
   (p2, [.full e, .full (a 0), .full (b 2)]), (p2, [.full e, .full (a 1), .full (b 1)]), (p2, [.full e, .full (a 2), .full (b 0)]),
   (p2, [.full e, .full (a 2), .full (b 2)]),
   (m, [.full e, .full q]), (one, [.full e, .full kap]),
   (one, [.full e, .full (c 0)]), (p1, [.full e, .full (c 1)]), (p2, [.full e, .full (c 2)]),
   (one, [.full e, .full (d 0)]), (p1, [.full e, .full (d 1)]), (p2, [.full e, .full (d 2)]),
   (neg one, [.full e, .full cp, .full (c 0)]), (neg p1, [.full e, .full cp, .full (c 1)]), (neg p2, [.full e, .full cp, .full (c 2)]),
   (neg one, [.full e, .full cp, .full (d 0)]), (neg p1, [.full e, .full cp, .full (d 1)]), (neg p2, [.full e, .full cp, .full (d 2)]),
   (neg one, [.full e, .full cm, .full (c 0)]), (neg p1, [.full e, .full cm, .full (c 1)]), (neg p2, [.full e, .full cm, .full (c 2)]),
   (neg one, [.full e, .full cm, .full (d 0)]), (neg p1, [.full e, .full cm, .full (d 1)]), (neg p2, [.full e, .full cm, .full (d 2)]),
   (one, [.full e, .full cp, .full (b 0)]), (p1, [.full e, .full cp, .full (c 0)]), (p2, [.full e, .full cp, .full (d 0)]),
   (one, [.full e, .full cm, .full (c 0)]), (one, [.full e, .full cm, .full (d 0)]),
   (neg one, [.full e, .full sv, .full v]), (neg one, [.full e, .full h])]

/-- The terms of a row's check, their tables read by `φ`, are `e` by the row's equation of the tables read by `φ`. -/
theorem rowTermsOf_eval (φ : Factor E → E) (β m : E) (e : Nat → E) (a b c d : Nat → Nat → E) (q kap sv cp cm v h : Nat → E) :
    evalWith φ (rowTermsOf (ringPow β 128) (ringPow β 256) m e a b c d q kap sv cp cm v h) =
      mul (φ (.full e)) (rowForm β m (fun i => φ (.full (a i))) (fun i => φ (.full (b i))) (fun i => φ (.full (c i)))
        (fun i => φ (.full (d i))) (φ (.full q)) (φ (.full kap)) (φ (.full sv)) (φ (.full cp)) (φ (.full cm)) (φ (.full v))
        (φ (.full h))) := by
  simp only [rowTermsOf, evalWith, prodWith, rowForm, bilE, comb3]
  generalize ringPow β 128 = p1
  generalize ringPow β 256 = p2
  field_alg

/-- The summand of the rows' check, as products of tables. -/
def rowTermsW (T : Nat → E) (G : Nat → Gate) (β : E) (ρ : List E) : List (Term E) :=
  rowTermsOf (ringPow β 128) (ringPow β 256) (m64E β) (eqTab ρ) (rd T G β 0) (rd T G β 1) (rd T G β 2) (rd T G β 3)
    (quotE T β) (kapE T β) (svE T) (cpE T) (cmE T) (valE T β) (carriesE T β)

theorem rowTermsW_sum (T : Nat → E) (G : Nat → Gate) (β : E) (ρ : List E) :
    cubeSum (rowTermsW T G β ρ) ρ.length = mle (rowDefectW T G β) ρ := by
  rw [← sum_eq_mul_eq_mle]
  unfold cubeSum
  apply sumTo_congr
  intro x _
  rw [evalTerms_eq]
  exact rowTermsOf_eval (fun f => f.tab x) β _ _ _ _ _ _ _ _ _ _ _ _ _

theorem rowTermsW_last (T : Nat → E) (G : Nat → Gate) (β : E) (ρ r : List E) :
    evalMle (rowTermsW T G β ρ) r = mul (mle (eqTab ρ) r)
      (rowForm β (m64E β) (fun i => mle (rd T G β 0 i) r) (fun i => mle (rd T G β 1 i) r) (fun i => mle (rd T G β 2 i) r)
        (fun i => mle (rd T G β 3 i) r) (mle (quotE T β) r) (mle (kapE T β) r) (mle (svE T) r) (mle (cpE T) r) (mle (cmE T) r)
        (mle (valE T β) r) (mle (carriesE T β) r)) := by
  rw [evalMle_eq]
  exact rowTermsOf_eval (fun f => mle f.tab r) β _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **Rows, the point.** Where some row's equation fails at `β`, at most `k / |S|` of the points `ρ` hide it. -/
theorem rowsW_point (S : List E) (hS : S.Nodup) (T : Nat → E) (G : Nat → Gate) (k : Nat) (β : E)
    (hbad : ∃ r, r < 2 ^ k ∧ rowDefectW T G β r ≠ zero) :
    ((tuples S k).filter fun ρ => decide (mle (rowDefectW T G β) ρ = zero)).length * S.length ≤ k * S.length ^ k :=
  mle_zero_count S hS _ _ hbad

/-- Terms whose factors are all `Factor.full` are valid. -/
theorem termsValid_of_full (ts : List (Term E)) (h : ∀ t ∈ ts, ∀ f ∈ t.2, ∃ g, f = Factor.full g) : TermsValid ts := by
  intro t ht f hf
  obtain ⟨g, rfl⟩ := h t ht f hf
  exact Factor.full_valid g

theorem termDeg_le_length (t : Term E) (i : Nat) : termDeg t i ≤ t.2.length :=
  List.length_filter_le _ _

/-- **Rows, the sum-check**: at most `3 k / |S|`. -/
theorem rowsW_sumcheck (S : List E) (hS : S.Nodup) (T : Nat → E) (G : Nat → Gate) (β : E) (ρ : List E)
    (hρ : mle (rowDefectW T G β) ρ ≠ zero) (P : List E → UniPoly E) :
    ((tuples S ρ.length).filter fun rs => decide
        (scRun P (fun _ => 3) [] zero rs = some (evalMle (rowTermsW T G β ρ) rs))).length * S.length
      ≤ degSum (fun _ => 3) 0 ρ.length * S.length ^ ρ.length := by
  refine sumcheck_sound_terms S hS ρ.length (rowTermsW T G β ρ) ?_ (fun _ => 3) ?_ P zero ?_
  · apply termsValid_of_full
    simp only [rowTermsW, rowTermsOf, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals exact ⟨_, rfl⟩
  · intro t ht i
    refine Nat.le_trans (termDeg_le_length t i) ?_
    revert t
    simp only [rowTermsW, rowTermsOf, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, List.length_cons,
      List.length_nil]
    omega
  · rw [rowTermsW_sum]; exact fun h => hρ h.symm

/-! ## Sums and products by index -/

theorem combine_snoc (γ x : E) : ∀ l : List E, combine γ (l ++ [x]) = add (combine γ l) (mul (ringPow γ l.length) x)
  | [] => by
    show add x (mul γ zero) = add zero (mul one x)
    rw [mul_zero, add_zero, zero_add, one_mul]
  | a :: l => by
    show add a (mul γ (combine γ (l ++ [x]))) = add (add a (mul γ (combine γ l))) (mul (mul γ (ringPow γ l.length)) x)
    rw [combine_snoc γ x l, left_distrib, mul_assoc, add_assoc]

/-- `combine` of values given by index, as a sum. -/
theorem combine_range (γ : E) (g : Nat → E) : ∀ n,
    combine γ ((List.range n).map g) = sumTo (fun j => mul (ringPow γ j) (g j)) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, combine_snoc, combine_range γ g n, List.length_map,
      List.length_range]
    rfl

/-- One address of a sum. -/
theorem sumTo_pick (a : Nat) (v : E) (f : Nat → E) : ∀ N, a < N →
    sumTo (fun s => mul (f s) (if a = s then v else zero)) N = mul v (f a)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, h => by
    show add (sumTo _ N) (mul (f N) (if a = N then v else zero)) = _
    by_cases ha : a = N
    · subst ha
      rw [sumTo_eq_zero a (fun i hi => by rw [ite_eq_right (by omega), mul_zero]), ite_eq_left rfl, zero_add, mul_comm]
    · rw [sumTo_pick a v f N (by omega), ite_eq_right ha, mul_zero, add_zero]

theorem prodTo_congr {f g : Nat → E} : ∀ n, (∀ i, i < n → f i = g i) → prodTo f n = prodTo g n
  | 0, _ => rfl
  | n + 1, h => by
    show mul (prodTo f n) (f n) = mul (prodTo g n) (g n)
    rw [prodTo_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem prodTo_succ_left (f : Nat → E) : ∀ n, prodTo f (n + 1) = mul (f 0) (prodTo (fun i => f (i + 1)) n)
  | 0 => by
    show mul one (f 0) = mul (f 0) one
    rw [one_mul, mul_one]
  | n + 1 => by
    show mul (prodTo f (n + 1)) (f (n + 1)) = mul (f 0) (mul (prodTo (fun i => f (i + 1)) n) (f (n + 1)))
    rw [prodTo_succ_left f n, mul_assoc]

theorem prodWith_snoc (φ : Factor E → E) (f : Factor E) : ∀ l : List (Factor E), prodWith φ (l ++ [f]) = mul (prodWith φ l) (φ f)
  | [] => by
    show mul (φ f) one = mul one (φ f)
    rw [mul_one, one_mul]
  | a :: l => by
    show mul (φ a) (prodWith φ (l ++ [f])) = mul (mul (φ a) (prodWith φ l)) (φ f)
    rw [prodWith_snoc φ f l, mul_assoc]

theorem prodWith_range (φ : Factor E → E) (g : Nat → Factor E) : ∀ n,
    prodWith φ ((List.range n).map g) = prodTo (fun i => φ (g i)) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, prodWith_snoc, prodWith_range φ g n]
    rfl

/-! ## The reads -/

/-- A sum over addresses against `wfun` is a sum over rows. -/
theorem wfun_sum (G : Nat → Gate) (k : Nat) (rstar : List E) (t N : Nat) (f : Nat → E)
    (hN : ∀ r, r < 2 ^ k → (G r).addr t < N) :
    sumTo (fun s => mul (wfun G k rstar t s) (f s)) N = sumTo (fun r => mul (eqTab rstar r) (f ((G r).addr t))) (2 ^ k) := by
  have h1 : ∀ s, s < N → mul (wfun G k rstar t s) (f s) =
      sumTo (fun r => mul (f s) (if (G r).addr t = s then eqTab rstar r else zero)) (2 ^ k) := by
    intro s _
    rw [sumTo_scale, mul_comm]
    rfl
  rw [sumTo_congr N h1, sumTo_swap]
  apply sumTo_congr
  intro r hr
  exact sumTo_pick _ _ _ N (hN r hr)

theorem addr_lt {G : Nat → Gate} {k nch : Nat} (hG : ∀ r, r < 2 ^ k → (G r).ok k nch = true) (t r : Nat) (hr : r < 2 ^ k) :
    (G r).addr t < 2 ^ (k + 5) := by
  have h := ((G r).ok_addr (hG r hr) t).1
  rw [Nat.pow_add]
  omega

/-- The reads' sum is the reads: `Σ_s wfun_t(r, s) mem_i(s)` over the addresses is the extension of `rd t i` at `r`. -/
theorem readTerms_sum (T : Nat → E) (G : Nat → Gate) (k nch : Nat) (hk : k + 5 ≤ 2 * nch) (hG : ∀ r, r < 2 ^ k → (G r).ok k nch = true)
    (c : CoinsW E) (hr : c.r.length = k) :
    cubeSum (readTerms T G k c) (k + 5) = combine c.mu (readTruths T G c) := by
  subst hr
  unfold cubeSum
  rw [readTruths, combine_range]
  have h1 : ∀ x, x < 2 ^ (c.r.length + 5) → evalTerms (readTerms T G c.r.length c) x =
      sumTo (fun j => mul (ringPow c.mu j) (mul (wfun G c.r.length c.r (j / 3) x) (memAt T c.beta (j % 3) x))) 12 := by
    intro x _
    rw [evalTerms_eq, readTerms, evalWith_range]
    apply sumTo_congr
    intro j _
    show mul _ (mul _ (mul _ one)) = _
    rw [mul_one]
    rfl
  rw [sumTo_congr _ h1, sumTo_swap]
  apply sumTo_congr
  intro j _
  rw [sumTo_scale, wfun_sum G c.r.length c.r (j / 3) _ _ (addr_lt hG _), sum_eq_mul_eq_mle]
  rfl

theorem readTerms_last (T : Nat → E) (G : Nat → Gate) (k : Nat) (c : CoinsW E) (ss : List E) :
    evalMle (readTerms T G k c) ss =
      combine c.mu ((List.range 12).map fun j => mul (mle (wfun G k c.r (j / 3)) ss) (mle (memAt T c.beta (j % 3)) ss)) := by
  rw [evalMle_eq, readTerms, evalWith_range, combine_range]
  apply sumTo_congr
  intro j _
  show mul _ (mul _ (mul _ one)) = _
  rw [mul_one]
  rfl

/-- **Reads, the sum-check.** A claimed combination that is not the true one passes on at most `2 (k + 5) / |S|` of the points `s`. -/
theorem reads_sumcheck (S : List E) (hS : S.Nodup) (T : Nat → E) (G : Nat → Gate) (k nch : Nat) (hk : k + 5 ≤ 2 * nch)
    (hG : ∀ r, r < 2 ^ k → (G r).ok k nch = true) (c : CoinsW E) (hr : c.r.length = k) (claim : E)
    (hne : claim ≠ combine c.mu (readTruths T G c)) (P : List E → UniPoly E) :
    ((tuples S (k + 5)).filter fun ss => decide
        (scRun P (fun _ => 2) [] claim ss = some (evalMle (readTerms T G k c) ss))).length * S.length
      ≤ degSum (fun _ => 2) 0 (k + 5) * S.length ^ (k + 5) := by
  refine sumcheck_sound_terms S hS (k + 5) (readTerms T G k c) ?_ (fun _ => 2) ?_ P claim ?_
  · apply termsValid_of_full
    intro t ht f hf
    simp only [readTerms, List.mem_map] at ht
    obtain ⟨j, _, rfl⟩ := ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact ⟨_, rfl⟩
  · intro t ht i
    refine Nat.le_trans (termDeg_le_length t i) ?_
    simp only [readTerms, List.mem_map] at ht
    obtain ⟨j, _, rfl⟩ := ht
    exact Nat.le_refl 2
  · rw [readTerms_sum T G k nch hk hG c hr]; exact hne

/-! ## The wires -/

theorem sub_one_zero : sub (one : E) zero = one := by field_alg

theorem chunkW_drop (s : List E) (c j : Nat) : chunkW s (c + 1) j = chunkW (s.drop 2) c j := by
  have e1 : 2 * (c + 1) = 2 + 2 * c := by omega
  have e2 : 2 * (c + 1) + 1 = 2 + (2 * c + 1) := by omega
  unfold chunkW
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [e2, e1]

/-- The product of the pairs' `eq` at the pairs of bits of an address is `eq` at the address. -/
theorem chunk_prod : ∀ (n : Nat) (s : List E) (a : Nat), s.length ≤ 2 * n → a < 2 ^ s.length →
    prodTo (fun ch => chunkW s ch (a / 4 ^ ch % 4)) n = eqTab s a
  | 0, s, a, hs, _ => by
    match s, hs with
    | [], _ => rfl
  | n + 1, s, a, hs, ha => by
    have hstep : prodTo (fun i => chunkW s (i + 1) (a / 4 ^ (i + 1) % 4)) n =
        prodTo (fun i => chunkW (s.drop 2) i (a / 4 / 4 ^ i % 4)) n := by
      apply prodTo_congr
      intro i _
      rw [chunkW_drop, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [prodTo_succ_left, hstep, Nat.pow_zero, Nat.div_one]
    match s, hs, ha with
    | [], _, ha =>
      have ha0 : a = 0 := by simpa using ha
      subst ha0
      rw [show List.drop 2 ([] : List E) = [] from rfl, chunk_prod n [] (0 / 4) (by simp) (by simp)]
      show mul (mul (sub one zero) (sub one zero)) one = one
      rw [sub_one_zero, mul_one, mul_one]
    | [x], _, ha =>
      have ha2 : a < 2 := by simpa using ha
      rw [show List.drop 2 [x] = [] from rfl, chunk_prod n [] (a / 4) (by simp) (by simp; omega)]
      show mul (mul (if a % 4 % 2 = 1 then x else sub one x) (if a % 4 / 2 = 1 then zero else sub one zero)) one =
        mul (if a % 2 = 1 then x else sub one x) one
      rw [show a % 4 % 2 = a % 2 by omega, ite_eq_right (show ¬ a % 4 / 2 = 1 by omega), sub_one_zero, mul_one]
    | x :: y :: s', hs, ha =>
      have ha4 : a / 4 < 2 ^ s'.length := by
        have : 2 ^ (x :: y :: s').length = 4 * 2 ^ s'.length := by
          simp only [List.length_cons, Nat.pow_succ]; omega
        omega
      rw [show List.drop 2 (x :: y :: s') = s' from rfl, chunk_prod n s' (a / 4) (by simp at hs; omega) ha4]
      show mul (mul (if a % 4 % 2 = 1 then x else sub one x) (if a % 4 / 2 = 1 then y else sub one y)) (eqTab s' (a / 4)) =
        mul (if a % 2 = 1 then x else sub one x) (mul (if a / 2 % 2 = 1 then y else sub one y) (eqTab s' (a / 2 / 2)))
      rw [show a % 4 % 2 = a % 2 by omega, show a % 4 / 2 = a / 2 % 2 by omega, show a / 2 / 2 = a / 4 by omega, mul_assoc]

/-- A factor of the wires' check, the fixed blocks being the wiring: `eq` of a pair of coordinates at the pair of bits of the address. -/
theorem eC_fixed {T : Nat → E} {G : Nat → Gate} {k nch : Nat} (hfix : FixedIs T G k nch) (s : List E) (t ch r : Nat)
    (hr : r < 2 ^ k) (ht : t < 4) (hch : ch < nch) :
    eC T s t ch r = chunkW s ch ((G r).addr t / 4 ^ ch % 4) := by
  unfold eC
  have h1 : ∀ j, j < 4 → mul (chunkW s ch j) (T (hotCell r t ch j)) =
      mul (chunkW s ch j) (if (G r).addr t / 4 ^ ch % 4 = j then one else zero) := by
    intro j hj
    rw [hfix.hot r t ch j hr ht hch hj]
    unfold bitE
    simp only [decide_eq_true_eq]
  rw [sumTo_congr 4 h1, sumTo_pick _ _ _ 4 (Nat.mod_lt _ (by omega)), one_mul]

/-- The wires' sum is the wires: with the fixed blocks the wiring `G`, the product of a slot's factors at a row is `eq(s, ·)` at the address
the row reads, so the sum over rows is `wfun` at `s`. -/
theorem wireTerms_sum (T : Nat → E) (G : Nat → Gate) (k nch : Nat) (hk : k + 5 ≤ 2 * nch) (hfix : FixedIs T G k nch)
    (hG : ∀ r, r < 2 ^ k → (G r).ok k nch = true) (c : CoinsW E) (hr : c.r.length = k) (hs : c.s.length = k + 5) :
    cubeSum (wireTerms nch T c) k = combine c.nu (wireTruths G k c) := by
  unfold cubeSum
  rw [wireTruths, combine_range]
  have h1 : ∀ x, x < 2 ^ k → evalTerms (wireTerms nch T c) x =
      sumTo (fun t => mul (ringPow c.nu t) (mul (eqTab c.r x) (eqTab c.s ((G x).addr t)))) 4 := by
    intro x hx
    rw [evalTerms_eq, wireTerms, evalWith_range]
    apply sumTo_congr
    intro t ht
    show mul _ (mul (eqTab c.r x) (prodWith _ ((List.range nch).map fun ch => Factor.full (eC T c.s t ch)))) = _
    rw [prodWith_range]
    show mul _ (mul _ (prodTo (fun ch => eC T c.s t ch x) nch)) = _
    rw [prodTo_congr nch (fun ch hch => eC_fixed hfix c.s t ch x hx ht hch),
      chunk_prod nch c.s _ (by omega) (by rw [hs]; exact addr_lt hG t x hx)]
  rw [sumTo_congr _ h1, sumTo_swap]
  apply sumTo_congr
  intro t _
  rw [sumTo_scale, ← sum_eq_mul_eq_mle, hs, ← wfun_sum G k c.r t (2 ^ (k + 5)) (eqTab c.s) (fun r hr' => addr_lt hG t r hr')]
  congr 1
  apply sumTo_congr
  intro x _
  exact mul_comm _ _

theorem wireTerms_last (nch : Nat) (T : Nat → E) (c : CoinsW E) (rs : List E) :
    evalMle (wireTerms nch T c) rs =
      mul (mle (eqTab c.r) rs) (combine c.nu ((List.range 4).map fun t => prodTo (fun ch => mle (eC T c.s t ch) rs) nch)) := by
  rw [evalMle_eq, wireTerms, evalWith_range, combine_range, ← sumTo_scale]
  apply sumTo_congr
  intro t _
  show mul _ (mul (mle (eqTab c.r) rs) (prodWith _ ((List.range nch).map fun ch => Factor.full (eC T c.s t ch)))) = _
  rw [prodWith_range]
  show mul _ (mul _ (prodTo (fun ch => mle (eC T c.s t ch) rs) nch)) = _
  rw [← mul_assoc, mul_comm (ringPow c.nu t), mul_assoc]

/-- **Wires, the sum-check**: at most `(nch + 1) k / |S|` of the points `r2`. -/
theorem wires_sumcheck (S : List E) (hS : S.Nodup) (T : Nat → E) (G : Nat → Gate) (k nch : Nat) (hk : k + 5 ≤ 2 * nch)
    (hfix : FixedIs T G k nch) (hG : ∀ r, r < 2 ^ k → (G r).ok k nch = true) (c : CoinsW E) (hr : c.r.length = k)
    (hs : c.s.length = k + 5) (claim : E) (hne : claim ≠ combine c.nu (wireTruths G k c)) (P : List E → UniPoly E) :
    ((tuples S k).filter fun rs => decide
        (scRun P (fun _ => nch + 1) [] claim rs = some (evalMle (wireTerms nch T c) rs))).length * S.length
      ≤ degSum (fun _ => nch + 1) 0 k * S.length ^ k := by
  refine sumcheck_sound_terms S hS k (wireTerms nch T c) ?_ (fun _ => nch + 1) ?_ P claim ?_
  · apply termsValid_of_full
    intro t ht f hf
    simp only [wireTerms, List.mem_map] at ht
    obtain ⟨j, _, rfl⟩ := ht
    simp only [List.mem_cons, List.mem_map] at hf
    rcases hf with rfl | ⟨ch, _, rfl⟩ <;> exact ⟨_, rfl⟩
  · intro t ht i
    refine Nat.le_trans (termDeg_le_length t i) ?_
    simp only [wireTerms, List.mem_map] at ht
    obtain ⟨j, _, rfl⟩ := ht
    simp only [List.length_cons, List.length_map, List.length_range]
    exact Nat.le_refl _
  · rw [wireTerms_sum T G k nch hk hfix hG c hr hs]; exact hne

/-! ## A row as limbs of digits -/

/-- What a row adds to its product, by its digits: the constant with one word of the second read and the first words of the third and
fourth (`cp`), with the first words of the third and fourth (`cm`), or with the third and fourth reads. -/
def addL (κ : List Nat) (b c d : Limbs) : Bool → Bool → Limbs
  | true, _ => ⟨nAdd κ (b.get 0), c.get 0, d.get 0⟩
  | false, true => ⟨nAdd (nAdd κ (c.get 0)) (d.get 0), [], []⟩
  | false, false => ⟨nAdd (nAdd κ (c.get 0)) (d.get 0), nAdd (c.get 1) (d.get 1), nAdd (c.get 2) (d.get 2)⟩

/-- The left of a row's equation: its value, or zero. -/
def valL (v : Limbs) : Bool → Limbs
  | true => v
  | false => ⟨[], [], []⟩

theorem nAdd_ok64 {l m : List Nat} {P Q : Nat} (hl : (∀ x ∈ l, x ≤ P) ∧ l.length ≤ 64) (hm : (∀ x ∈ m, x ≤ Q) ∧ m.length ≤ 64) :
    (∀ x ∈ nAdd l m, x ≤ P + Q) ∧ (nAdd l m).length ≤ 64 :=
  ⟨nAdd_le _ _ _ _ hl.1 hm.1, by rw [length_nAdd]; exact Nat.max_le.mpr ⟨hl.2, hm.2⟩⟩

theorem ok64_mono {l : List Nat} {P Q : Nat} (hl : (∀ x ∈ l, x ≤ P) ∧ l.length ≤ 64) (h : P ≤ Q) :
    (∀ x ∈ l, x ≤ Q) ∧ l.length ≤ 64 :=
  ⟨fun x hx => Nat.le_trans (hl.1 x hx) h, hl.2⟩

theorem nil_ok64 : (∀ x ∈ ([] : List Nat), x ≤ 0) ∧ ([] : List Nat).length ≤ 64 :=
  ⟨fun _ hx => absurd hx List.not_mem_nil, Nat.zero_le _⟩

theorem addL_ok {κ : List Nat} {b c d : Limbs} (hκ : (∀ x ∈ κ, x ≤ 4) ∧ κ.length ≤ 64)
    (hb : ∀ e, (∀ x ∈ b.get e, x ≤ 4) ∧ (b.get e).length ≤ 64) (hc : ∀ e, (∀ x ∈ c.get e, x ≤ 4) ∧ (c.get e).length ≤ 64)
    (hd : ∀ e, (∀ x ∈ d.get e, x ≤ 4) ∧ (d.get e).length ≤ 64) (cp cm : Bool) :
    ∀ e, (∀ x ∈ (addL κ b c d cp cm).get e, x ≤ 16) ∧ ((addL κ b c d cp cm).get e).length ≤ 64 := by
  intro e
  match cp, cm, e with
  | true, _, 0 => exact ok64_mono (nAdd_ok64 hκ (hb 0)) (by omega)
  | true, _, 1 => exact ok64_mono (hc 0) (by omega)
  | true, _, _ + 2 => exact ok64_mono (hd 0) (by omega)
  | false, true, 0 => exact ok64_mono (nAdd_ok64 (nAdd_ok64 hκ (hc 0)) (hd 0)) (by omega)
  | false, true, 1 => exact ok64_mono nil_ok64 (by omega)
  | false, true, _ + 2 => exact ok64_mono nil_ok64 (by omega)
  | false, false, 0 => exact ok64_mono (nAdd_ok64 (nAdd_ok64 hκ (hc 0)) (hd 0)) (by omega)
  | false, false, 1 => exact ok64_mono (nAdd_ok64 (hc 1) (hd 1)) (by omega)
  | false, false, _ + 2 => exact ok64_mono (nAdd_ok64 (hc 2) (hd 2)) (by omega)

theorem valL_ok {v : Limbs} (hv : ∀ e, (∀ x ∈ v.get e, x ≤ 4) ∧ (v.get e).length ≤ 64) (sv : Bool) :
    ∀ e, (∀ x ∈ (valL v sv).get e, x ≤ 4) ∧ ((valL v sv).get e).length ≤ 64 := by
  intro e
  match sv, e with
  | true, e => exact hv e
  | false, 0 => exact ok64_mono nil_ok64 (by omega)
  | false, 1 => exact ok64_mono nil_ok64 (by omega)
  | false, _ + 2 => exact ok64_mono nil_ok64 (by omega)

/-- The limbs of a row are what `row_pointsK` asks. -/
theorem rowOk_of {a b c d q v h : Limbs} {κ : List Nat} (sv cp cm : Bool)
    (ha : ∀ e, (∀ x ∈ a.get e, x ≤ 4) ∧ (a.get e).length ≤ 64) (hb : ∀ e, (∀ x ∈ b.get e, x ≤ 4) ∧ (b.get e).length ≤ 64)
    (hc : ∀ e, (∀ x ∈ c.get e, x ≤ 4) ∧ (c.get e).length ≤ 64) (hd : ∀ e, (∀ x ∈ d.get e, x ≤ 4) ∧ (d.get e).length ≤ 64)
    (hq : ∀ e, (∀ x ∈ q.get e, x ≤ 4) ∧ (q.get e).length ≤ 64) (hv : ∀ e, (∀ x ∈ v.get e, x ≤ 4) ∧ (v.get e).length ≤ 64)
    (hκ : (∀ x ∈ κ, x ≤ 4) ∧ κ.length ≤ 64) (hh : ∀ e, (h.get e).length ≤ 128 ∧ ∀ x ∈ h.get e, x ≤ 624) :
    RowOkK a b q (addL κ b c d cp cm) (valL v sv) h where
  a1 := fun e => (ha e).1
  b1 := fun e => (hb e).1
  q1 := fun e => (hq e).1
  c1 := fun e => (addL_ok hκ hb hc hd cp cm e).1
  v1 := fun e => (valL_ok hv sv e).1
  h1 := fun e => (hh e).2
  al := fun e => (ha e).2
  bl := fun e => (hb e).2
  ql := fun e => (hq e).2
  cl := fun e => (addL_ok hκ hb hc hd cp cm e).2
  vl := fun e => (valL_ok hv sv e).2
  hl := fun e => (hh e).1

/-- The value a row adds. -/
theorem valueOf_addL {κ : List Nat} {b c d : Limbs} (hκ : κ.length ≤ 64) (hb : ∀ e, (b.get e).length ≤ 64)
    (hc : ∀ e, (c.get e).length ≤ 64) (hd : ∀ e, (d.get e).length ≤ 64) (cp cm : Bool) :
    valueOf (addL κ b c d cp cm) =
      if cp then K192.mk3 (add (limbOf κ) (limbOf (b.get 0))) (limbOf (c.get 0)) (limbOf (d.get 0))
      else if cm then K192.mk3 (add (limbOf κ) (add (limbOf (c.get 0)) (limbOf (d.get 0)))) zero zero
      else add (K192.mk3 (limbOf κ) zero zero) (add (valueOf c) (valueOf d)) := by
  have hκc : (nAdd κ (c.get 0)).length ≤ 64 := by rw [length_nAdd]; exact Nat.max_le.mpr ⟨hκ, hc 0⟩
  match cp, cm with
  | true, _ =>
    show K192.mk3 (limbOf (nAdd κ (b.get 0))) _ _ = K192.mk3 _ _ _
    rw [limbOf_nAdd _ _ hκ (hb 0)]
    rfl
  | false, true =>
    show K192.mk3 (limbOf (nAdd (nAdd κ (c.get 0)) (d.get 0))) (limbOf []) (limbOf []) = K192.mk3 _ _ _
    rw [limbOf_nAdd _ _ hκc (hd 0), limbOf_nAdd _ _ hκ (hc 0), limbOf_nil, add_assoc]
  | false, false =>
    show K192.mk3 (limbOf (nAdd (nAdd κ (c.get 0)) (d.get 0))) (limbOf (nAdd (c.get 1) (d.get 1))) (limbOf (nAdd (c.get 2) (d.get 2))) =
      add (K192.mk3 (limbOf κ) zero zero) (add (K192.mk3 (limbOf (c.get 0)) (limbOf (c.get 1)) (limbOf (c.get 2)))
        (K192.mk3 (limbOf (d.get 0)) (limbOf (d.get 1)) (limbOf (d.get 2))))
    rw [limbOf_nAdd _ _ hκc (hd 0), limbOf_nAdd _ _ hκ (hc 0), limbOf_nAdd _ _ (hc 1) (hd 1), limbOf_nAdd _ _ (hc 2) (hd 2), mk3_add,
      mk3_add, zero_add, zero_add, add_assoc]

theorem valueOf_valL (v : Limbs) (sv : Bool) : valueOf (valL v sv) = if sv then valueOf v else zero := by
  match sv with
  | true => rfl
  | false =>
    show K192.mk3 (limbOf []) (limbOf []) (limbOf []) = zero
    rw [limbOf_nil]
    rfl

theorem comb3_congr (β : E) {x y : Nat → E} (h : ∀ e, e < 3 → x e = y e) : comb3 β x = comb3 β y := by
  unfold comb3
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]

/-- A row's equation reads three words of each of its reads. -/
theorem rowForm_congr (β m : E) {a a' b b' c c' d d' : Nat → E} (ha : ∀ i, i < 3 → a i = a' i) (hb : ∀ i, i < 3 → b i = b' i)
    (hc : ∀ i, i < 3 → c i = c' i) (hd : ∀ i, i < 3 → d i = d' i) (q kap sv cp cm v h : E) :
    rowForm β m a b c d q kap sv cp cm v h = rowForm β m a' b' c' d' q kap sv cp cm v h := by
  simp only [rowForm, bilE, comb3, ha 0 (by omega), ha 1 (by omega), ha 2 (by omega), hb 0 (by omega), hb 1 (by omega),
    hb 2 (by omega), hc 0 (by omega), hc 1 (by omega), hc 2 (by omega), hd 0 (by omega), hd 1 (by omega), hd 2 (by omega)]

/-- A row's equation of the values of digits at `β` is the one identity of `Dsig.LastProof.K192Row` at `β`, its two sides subtracted. -/
theorem rowForm_kron (β : E) (a b c d q v h : Limbs) (κ : List Nat) (sv cp cm : Bool) (hf : (cp && cm) = false)
    (hl : ∀ e, (lhsK a b q (addL κ b c d cp cm) e).length ≤ 128) (hr : ∀ e, (rhsK (valL v sv) h e).length ≤ 128) :
    rowForm β (m64E β) (fun i => evN β (a.get i)) (fun i => evN β (b.get i)) (fun i => evN β (c.get i)) (fun i => evN β (d.get i))
      (comb3 β fun e => evN β (q.get e)) (evN β κ) (bitE sv) (bitE cp) (bitE cm) (comb3 β fun e => evN β (v.get e))
      (comb3 β fun e => mul (natToRing 2) (evN β (h.get e))) =
    sub (evN β (kron (lhsK a b q (addL κ b c d cp cm)))) (evN β (kron (rhsK (valL v sv) h))) := by
  rw [evN_kron β _ (hl 0) (hl 1), evN_kron β _ (hr 0) (hr 1)]
  simp only [lhsK, rhsK, prodLimb, evN_nAdd, evN_nMul, evN_nScale, rowForm, bilE, comb3, m64E, Limbs.get]
  generalize ringPow β 128 = p1
  generalize ringPow β 256 = p2
  generalize evN β (modN GF64.m64) = m
  generalize (natToRing 2 : E) = two
  match sv, cp, cm, hf with
  | true, true, false, _ => simp only [addL, valL, Limbs.get, bitE, evN_nAdd, ↓reduceIte, Bool.false_eq_true]; field_alg
  | true, false, true, _ => simp only [addL, valL, Limbs.get, bitE, evN_nAdd, evN_nil, ↓reduceIte, Bool.false_eq_true]; field_alg
  | true, false, false, _ => simp only [addL, valL, Limbs.get, bitE, evN_nAdd, ↓reduceIte, Bool.false_eq_true]; field_alg
  | false, true, false, _ => simp only [addL, valL, Limbs.get, bitE, evN_nAdd, evN_nil, ↓reduceIte, Bool.false_eq_true]; field_alg
  | false, false, true, _ => simp only [addL, valL, Limbs.get, bitE, evN_nAdd, evN_nil, ↓reduceIte, Bool.false_eq_true]; field_alg
  | false, false, false, _ => simp only [addL, valL, Limbs.get, bitE, evN_nAdd, evN_nil, ↓reduceIte, Bool.false_eq_true]; field_alg

/-! ## The table's digits -/

theorem cellAt_lt {k r b u : Nat} (hr : r < 2 ^ k) (hb : b < 32) (hu : u < 64) : cellAt r b u < 2 ^ (11 + k) := by
  unfold cellAt
  rw [Nat.pow_add]
  omega

theorem blockDigits_length (T : Nat → E) (r b : Nat) : (blockDigits T r b).length = 64 := by
  simp [blockDigits]

theorem blockDigits_ok (T : Nat → E) (r b : Nat) : (∀ x ∈ blockDigits T r b, x ≤ 4) ∧ (blockDigits T r b).length ≤ 64 := by
  refine ⟨fun x hx => ?_, Nat.le_of_eq (blockDigits_length T r b)⟩
  simp only [blockDigits, List.mem_map] at hx
  obtain ⟨u, _, rfl⟩ := hx
  exact dig_le _

/-- A block of digits at `β` is its digits at `β`. -/
theorem blockAt_eq {T : Nat → E} {k : Nat} (hT : Cells T (11 + k)) (β : E) {r b : Nat} (hr : r < 2 ^ k) (hb : b < 32) :
    blockAt T β r b = evN β (blockDigits T r b) := by
  rw [blockDigits, evN_range, blockAt]
  apply sumTo_congr
  intro u hu
  rw [natToRing_dig (hT _ (cellAt_lt hr hb hu))]

/-- Three blocks of a row from block `b`, by their digits. -/
def rowL (T : Nat → E) (r b : Nat) : Limbs := ⟨blockDigits T r b, blockDigits T r (b + 1), blockDigits T r (b + 2)⟩

/-- The three blocks at an address. -/
def rdL (T : Nat → E) (a : Nat) : Limbs := rowL T (a / 32) (a % 32)

theorem rowL_ok (T : Nat → E) (r b : Nat) : ∀ e, (∀ x ∈ (rowL T r b).get e, x ≤ 4) ∧ ((rowL T r b).get e).length ≤ 64
  | 0 => blockDigits_ok T r b
  | 1 => blockDigits_ok T r (b + 1)
  | _ + 2 => blockDigits_ok T r (b + 2)

theorem rowL_evN {T : Nat → E} {k : Nat} (hT : Cells T (11 + k)) (β : E) {r b : Nat} (hr : r < 2 ^ k) (hb : b + 2 < 32) :
    ∀ e, e < 3 → blockAt T β r (b + e) = evN β ((rowL T r b).get e)
  | 0, _ => blockAt_eq hT β hr (by omega)
  | 1, _ => blockAt_eq hT β hr (by omega)
  | 2, _ => blockAt_eq hT β hr (by omega)

theorem rowL_evN0 {T : Nat → E} {k : Nat} (hT : Cells T (11 + k)) (β : E) {r : Nat} (hr : r < 2 ^ k) :
    ∀ e, e < 3 → blockAt T β r e = evN β ((rowL T r 0).get e)
  | 0, _ => blockAt_eq hT β hr (by omega)
  | 1, _ => blockAt_eq hT β hr (by omega)
  | 2, _ => blockAt_eq hT β hr (by omega)

/-- A word read at an address of the table is the digits of its block at `β`. -/
theorem memAt_evN {T : Nat → E} {k : Nat} (hT : Cells T (11 + k)) (β : E) {a : Nat} (ha : a < 32 * 2 ^ k) (ha' : a % 32 ≤ 29)
    (i : Nat) (hi : i < 3) : memAt T β i a = evN β ((rdL T a).get i) := by
  unfold memAt
  rw [ite_eq_left (by omega)]
  exact rowL_evN hT β (Nat.div_lt_of_lt_mul ha) (by omega) i hi

/-- Three blocks from block `b` of a row are the value at their address. -/
theorem valueOf_rowL (T : Nat → E) (r b : Nat) (hb : b ≤ 29) : valueOf (rowL T r b) = memValue (memWord T) (32 * r + b) := by
  show K192.mk3 (limbOf (blockDigits T r b)) (limbOf (blockDigits T r (b + 1))) (limbOf (blockDigits T r (b + 2))) =
    K192.mk3 (limbOf (blockDigits T ((32 * r + b) / 32) ((32 * r + b) % 32)))
      (limbOf (blockDigits T ((32 * r + b + 1) / 32) ((32 * r + b + 1) % 32)))
      (limbOf (blockDigits T ((32 * r + b + 2) / 32) ((32 * r + b + 2) % 32)))
  rw [show (32 * r + b) / 32 = r by omega, show (32 * r + b) % 32 = b by omega, show (32 * r + b + 1) / 32 = r by omega,
    show (32 * r + b + 1) % 32 = b + 1 by omega, show (32 * r + b + 2) / 32 = r by omega, show (32 * r + b + 2) % 32 = b + 2 by omega]

theorem valueOf_rdL (T : Nat → E) (a : Nat) (ha : a % 32 ≤ 29) : valueOf (rdL T a) = memValue (memWord T) a := by
  rw [rdL, valueOf_rowL T _ _ ha, Nat.div_add_mod]

theorem dig_bitE (b : Bool) : dig (bitE b : E) = b.toNat := by
  cases b
  · show dig (zero : E) = 0
    unfold dig
    rw [ite_eq_left rfl]
  · show dig (one : E) = 1
    unfold dig
    rw [ite_eq_right (fun h => LawfulIntegralDomain.zero_ne_one h.symm), ite_eq_left rfl]

/-- The constant's block is the constant. -/
theorem limbOf_kappa {T : Nat → E} {G : Nat → Gate} {k nch : Nat} (hfix : FixedIs T G k nch) {r : Nat} (hr : r < 2 ^ k) :
    limbOf (blockDigits T r 27) = GF2_64.ofNat (G r).kappa := by
  rw [← limbOf_bits]
  congr 1
  apply List.map_congr_left
  intro u hu
  rw [hfix.kappa r u hr (List.mem_range.mp hu), dig_bitE]

/-! ## The carries -/

/-- Digit `j` of the carries of identity `e`, by place. -/
def carD (T : Nat → E) (r e j : Nat) : List Nat := blockDigits T r (6 + 6 * e + 2 * j) ++ blockDigits T r (6 + 6 * e + 2 * j + 1)

/-- The fourth digit of the carries of identity `e`, by place. -/
def carX (T : Nat → E) (r e : Nat) : List Nat :=
  if e = 0 then [] else List.replicate 32 0 ++ nScale 125 (blockDigits T r (23 + e))

/-- The carries of identity `e`. -/
def carW (T : Nat → E) (r e : Nat) : List Nat :=
  nAdd (nAdd (nAdd (carD T r e 0) (nScale 5 (carD T r e 1))) (nScale 25 (carD T r e 2))) (carX T r e)

def carL (T : Nat → E) (r : Nat) : Limbs := ⟨carW T r 0, carW T r 1, carW T r 2⟩

theorem carD_ok (T : Nat → E) (r e j : Nat) : (carD T r e j).length ≤ 128 ∧ ∀ x ∈ carD T r e j, x ≤ 4 := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [carD, List.length_append, blockDigits_length, blockDigits_length]
    omega
  · rcases List.mem_append.mp hx with h | h
    · exact (blockDigits_ok T r _).1 x h
    · exact (blockDigits_ok T r _).1 x h

theorem carX_ok (T : Nat → E) (r e : Nat) : (carX T r e).length ≤ 128 ∧ ∀ x ∈ carX T r e, x ≤ 500 := by
  unfold carX
  split
  · exact ⟨Nat.zero_le _, fun _ hx => absurd hx List.not_mem_nil⟩
  · refine ⟨?_, fun x hx => ?_⟩
    · rw [List.length_append, List.length_replicate, nScale, List.length_map, blockDigits_length]
      omega
    · rcases List.mem_append.mp hx with h | h
      · rw [(List.mem_replicate.mp h).2]; omega
      · exact nScale_le 125 4 _ (blockDigits_ok T r _).1 x h

theorem carW_ok (T : Nat → E) (r e : Nat) : (carW T r e).length ≤ 128 ∧ ∀ x ∈ carW T r e, x ≤ 624 := by
  have h5 : (nScale 5 (carD T r e 1)).length ≤ 128 ∧ ∀ x ∈ nScale 5 (carD T r e 1), x ≤ 5 * 4 :=
    ⟨by rw [nScale, List.length_map]; exact (carD_ok T r e 1).1, nScale_le 5 4 _ (carD_ok T r e 1).2⟩
  have h25 : (nScale 25 (carD T r e 2)).length ≤ 128 ∧ ∀ x ∈ nScale 25 (carD T r e 2), x ≤ 25 * 4 :=
    ⟨by rw [nScale, List.length_map]; exact (carD_ok T r e 2).1, nScale_le 25 4 _ (carD_ok T r e 2).2⟩
  exact nAdd_bounds (nAdd_bounds (nAdd_bounds (carD_ok T r e 0) h5) h25) (carX_ok T r e)

theorem carL_ok (T : Nat → E) (r : Nat) : ∀ e, ((carL T r).get e).length ≤ 128 ∧ ∀ x ∈ (carL T r).get e, x ≤ 624
  | 0 => carW_ok T r 0
  | 1 => carW_ok T r 1
  | _ + 2 => carW_ok T r 2

theorem evN_replicate_zero (x : E) (n : Nat) : evN x (List.replicate n 0) = zero :=
  evN_congr x _ [] (getD_pad [] n)

theorem sumTo_three (f : Nat → E) : sumTo f 3 = add (add (add zero (f 0)) (f 1)) (f 2) := rfl

/-- Twice the carries of an identity at `β` are twice their digits at `β`. -/
theorem carryE_eq {T : Nat → E} {k : Nat} (hT : Cells T (11 + k)) (β : E) {r : Nat} (hr : r < 2 ^ k) (e : Nat) (he : e < 3) :
    carryE T β r e = mul (natToRing 2) (evN β (carW T r e)) := by
  have hD : ∀ j, j < 3 → evN β (carD T r e j) =
      add (blockAt T β r (6 + 6 * e + 2 * j)) (mul (ringPow β 64) (blockAt T β r (6 + 6 * e + 2 * j + 1))) := by
    intro j hj
    rw [carD, evN_append, blockDigits_length, blockAt_eq hT β hr (by omega), blockAt_eq hT β hr (by omega)]
  have hX : evN β (carX T r e) = if e = 0 then zero else mul (mul (natToRing 125) (ringPow β 32)) (blockAt T β r (23 + e)) := by
    unfold carX
    by_cases h0 : e = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
      rfl
    · rw [ite_eq_right h0, ite_eq_right h0, evN_append, evN_replicate_zero, List.length_replicate, zero_add, evN_nScale,
        blockAt_eq hT β hr (by omega), ← mul_assoc, mul_comm (ringPow β 32)]
  unfold carryE carW
  rw [evN_nAdd, evN_nAdd, evN_nAdd, evN_nScale, evN_nScale, hD 0 (by omega), hD 1 (by omega), hD 2 (by omega), hX, sumTo_three,
    natToRing_mul, natToRing_mul, natToRing_mul, show (natToRing (5 ^ 0) : E) = one from natToRing_one',
    show (natToRing 250 : E) = mul (natToRing 2) (natToRing 125) from natToRing_mul 2 125]
  by_cases h0 : e = 0
  · simp only [h0, ↓reduceIte]
    field_alg
  · simp only [h0, ↓reduceIte]
    field_alg

/-! ## A row's defect as the identity of `K192Row` -/

/-- The limbs of row `r`: the two factors, the quotients, what is added, the value, the carries. -/
theorem rowW_ok (T : Nat → E) (g : Gate) (r : Nat) :
    RowOkK (rdL T g.a0) (rdL T g.a1) (rowL T r 3) (addL (blockDigits T r 27) (rdL T g.a1) (rdL T g.a2) (rdL T g.a3) g.cp g.cm)
      (valL (rowL T r 0) g.sv) (carL T r) :=
  rowOk_of g.sv g.cp g.cm (rowL_ok T _ _) (rowL_ok T _ _) (rowL_ok T _ _) (rowL_ok T _ _) (rowL_ok T _ _) (rowL_ok T _ _)
    (blockDigits_ok T r 27) (carL_ok T r)

/-- The defect of a row of digits whose fixed blocks are the wiring, at `β`: the two sides of its identity at `β`, subtracted. -/
theorem rowDefectW_kron {T : Nat → E} {G : Nat → Gate} {k nch : Nat} (hT : Cells T (11 + k)) (hfix : FixedIs T G k nch)
    (hG : ∀ r, r < 2 ^ k → (G r).ok k nch = true) (β : E) {r : Nat} (hr : r < 2 ^ k) :
    rowDefectW T G β r =
      sub (evN β (kron (lhsK (rdL T (G r).a0) (rdL T (G r).a1) (rowL T r 3)
          (addL (blockDigits T r 27) (rdL T (G r).a1) (rdL T (G r).a2) (rdL T (G r).a3) (G r).cp (G r).cm))))
        (evN β (kron (rhsK (valL (rowL T r 0) (G r).sv) (carL T r)))) := by
  have hok := (G r).ok_addr (hG r hr)
  have hrow := rowW_ok T (G r) r
  rw [← rowForm_kron β _ _ _ _ _ _ _ _ _ _ _ ((G r).ok_flags (hG r hr)) (fun e => (lhsK_bounds hrow e).1)
    (fun e => (rhsK_bounds hrow e).1)]
  unfold rowDefectW
  rw [show svE T r = bitE (G r).sv from hfix.sv r hr, show cpE T r = bitE (G r).cp from hfix.cp r hr,
    show cmE T r = bitE (G r).cm from hfix.cm r hr,
    show kapE T β r = evN β (blockDigits T r 27) from blockAt_eq hT β hr (by omega),
    show quotE T β r = comb3 β (fun e => evN β ((rowL T r 3).get e)) from comb3_congr β (rowL_evN hT β hr (by omega)),
    show valE T β r = comb3 β (fun e => evN β ((rowL T r 0).get e)) from comb3_congr β (rowL_evN0 hT β hr),
    show carriesE T β r = comb3 β (fun e => mul (natToRing 2) (evN β ((carL T r).get e))) from
      comb3_congr β (fun e he => by
        rw [carryE_eq hT β hr e he]
        match e, he with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl)]
  exact rowForm_congr β _ (fun i hi => memAt_evN hT β (hok 0).1 (hok 0).2.1 i hi) (fun i hi => memAt_evN hT β (hok 1).1 (hok 1).2.1 i hi)
    (fun i hi => memAt_evN hT β (hok 2).1 (hok 2).2.1 i hi) (fun i hi => memAt_evN hT β (hok 3).1 (hok 3).2.1 i hi) _ _ _ _ _ _ _

/-- Where the limbs of a row satisfy their identity's conclusion, the row holds. -/
theorem rowHolds_of_value {T : Nat → E} {G : Nat → Gate} {k nch : Nat} (hfix : FixedIs T G k nch)
    (hG : ∀ r, r < 2 ^ k → (G r).ok k nch = true) {r : Nat} (hr : r < 2 ^ k)
    (h : valueOf (valL (rowL T r 0) (G r).sv) = add (mul (valueOf (rdL T (G r).a0)) (valueOf (rdL T (G r).a1)))
      (valueOf (addL (blockDigits T r 27) (rdL T (G r).a1) (rdL T (G r).a2) (rdL T (G r).a3) (G r).cp (G r).cm))) :
    RowHolds (memWord T) (G r) r := by
  have hok := (G r).ok_addr (hG r hr)
  rw [valueOf_valL, valueOf_addL (b := rdL T (G r).a1) (c := rdL T (G r).a2) (d := rdL T (G r).a3) (blockDigits_ok T r 27).2
    (fun e => (rowL_ok T _ _ e).2) (fun e => (rowL_ok T _ _ e).2) (fun e => (rowL_ok T _ _ e).2), valueOf_rowL T r 0 (by omega), valueOf_rdL T (G r).a0 (hok 0).2.1, valueOf_rdL T (G r).a1 (hok 1).2.1,
    valueOf_rdL T (G r).a2 (hok 2).2.1, valueOf_rdL T (G r).a3 (hok 3).2.1, limbOf_kappa hfix hr] at h
  exact h

/-! ## The public rows -/

/-- **The public rows, the point.** Where a public row differs from its value at `β`, at most `4 / |S|` of the points `ξ` hide it. -/
theorem pub_point (S : List E) (hS : S.Nodup) (T : Nat → E) (β : E) (pub : Nat → Limbs)
    (hbad : ∃ j, j < 16 ∧ pubDefect T β pub j ≠ zero) :
    ((tuples S 4).filter fun ξ => decide (pubRowsE T β ξ = pubE β ξ pub)).length * S.length ≤ 4 * S.length ^ 4 := by
  have hf : ((tuples S 4).filter fun ξ => decide (pubRowsE T β ξ = pubE β ξ pub)) =
      (tuples S 4).filter fun ξ => decide (mle (pubDefect T β pub) ξ = zero) := by
    apply List.filter_congr
    intro ξ hξ
    have hl := tuples_length S 4 ξ hξ
    have e : mle (pubDefect T β pub) ξ = sub (pubRowsE T β ξ) (pubE β ξ pub) := by
      show mle (fun j => sub (valE T β (16 + j)) (evN β (kron (pub j).get))) ξ = _
      rw [mle_sub, ← sum_eq_mul_eq_mle, ← sum_eq_mul_eq_mle, hl]
      rfl
    rw [e]
    exact decide_eq_decide.mpr ⟨fun h => by rw [h, sub_self], fun h => LawfulCommRing.eq_of_sub_eq_zero h⟩
  rw [hf]
  exact mle_zero_count S hS _ 4 hbad

/-! ## The point `β` -/

/-- A public row at `β` is its digits at `β`. -/
theorem valE_kron {T : Nat → E} {k : Nat} (hT : Cells T (11 + k)) (β : E) {r : Nat} (hr : r < 2 ^ k) :
    valE T β r = evN β (kron (rowL T r 0).get) := by
  rw [evN_kron β _ (Nat.le_trans (rowL_ok T r 0 0).2 (by omega)) (Nat.le_trans (rowL_ok T r 0 1).2 (by omega))]
  exact comb3_congr β (rowL_evN0 hT β hr)

/-- **The point `β`.** Where the digits of `T` are not a wired table of the public values, every row's defect and every public row's is zero
at no more than `383` points `β`. `pub` is of bits, 64 a word. -/
theorem beta_pointsW (p : Nat) (hp : 5400 < p)
    (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (k nch : Nat) (hk5 : 5 ≤ k) (G : Nat → Gate) (hG : ∀ r, r < 2 ^ k → (G r).ok k nch = true)
    (pub : Nat → Limbs) (hpub : ∀ j e, (∀ x ∈ (pub j).get e, x ≤ 1) ∧ ((pub j).get e).length ≤ 64)
    (T : Nat → E) (hT : Cells T (11 + k)) (hfix : FixedIs T G k nch) (hbad : ¬ Wired k G pub T)
    (S : List E) (hS : S.Nodup) :
    (S.filter fun β => decide ((∀ r, r < 2 ^ k → rowDefectW T G β r = zero) ∧ ∀ j, j < 16 → pubDefect T β pub j = zero)).length ≤ 383 := by
  by_cases hrows : ∀ r, r < 2 ^ k → RowHolds (memWord T) (G r) r
  · have hex : ∃ j, j < 16 ∧ memValue (memWord T) (32 * (16 + j)) ≠ valueOf (pub j) :=
      Classical.byContradiction fun hno => hbad ⟨hrows, fun j hj => Classical.byContradiction fun h => hno ⟨j, hj, h⟩⟩
    obtain ⟨j, hj, hne⟩ := hex
    have hr : 16 + j < 2 ^ k := by
      have : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk5
      omega
    have hL := kron_bounds (rowL T (16 + j) 0).get 4 (fun e => Nat.le_trans (rowL_ok T _ _ e).2 (by omega)) fun e => (rowL_ok T _ _ e).1
    have hR := kron_bounds (pub j).get 1 (fun e => Nat.le_trans (hpub j e).2 (by omega)) fun e => (hpub j e).1
    refine Nat.le_trans (length_filter_mono S _ _ fun β _ hβ => ?_)
      (evN_agree_le p 383 (by omega) hinj (kron (rowL T (16 + j) 0).get) (kron (pub j).get)
        (fun x hx => by have := hL.2 x hx; omega) (fun x hx => by have := hR.2 x hx; omega) hL.1 hR.1 (fun hco => hne ?_) S hS)
    · have h := (of_decide_eq_true hβ).2 j hj
      rw [pubDefect, valE_kron hT β hr] at h
      exact decide_eq_true (LawfulCommRing.eq_of_sub_eq_zero h)
    · have hw : ∀ e, e < 3 → limbOf ((rowL T (16 + j) 0).get e) = limbOf ((pub j).get e) := fun e he =>
        limbOf_congr _ _ fun n hn => by
          rw [← kron_getD _ (Nat.le_trans (rowL_ok T _ _ 0).2 (by omega)) (Nat.le_trans (rowL_ok T _ _ 1).2 (by omega)) e n he
              (by omega),
            ← kron_getD (pub j).get (Nat.le_trans (hpub j 0).2 (by omega)) (Nat.le_trans (hpub j 1).2 (by omega)) e n he (by omega),
            hco]
      rw [show 32 * (16 + j) = 32 * (16 + j) + 0 from rfl, ← valueOf_rowL T _ 0 (by omega)]
      show K192.mk3 (limbOf ((rowL T (16 + j) 0).get 0)) (limbOf ((rowL T (16 + j) 0).get 1)) (limbOf ((rowL T (16 + j) 0).get 2)) = _
      rw [hw 0 (by omega), hw 1 (by omega), hw 2 (by omega)]
      rfl
  · have hex : ∃ r, r < 2 ^ k ∧ ¬ RowHolds (memWord T) (G r) r :=
      Classical.byContradiction fun hno => hrows fun r hr => Classical.byContradiction fun h => hno ⟨r, hr, h⟩
    obtain ⟨r, hr, hne⟩ := hex
    refine Nat.le_trans (length_filter_mono S _ _ fun β _ hβ => ?_)
      (row_pointsK p hp hinj (rowW_ok T (G r) r) (fun h => hne (rowHolds_of_value hfix hG hr h)) S hS)
    have h := (of_decide_eq_true hβ).1 r hr
    rw [rowDefectW_kron hT hfix hG β hr] at h
    exact decide_eq_true (LawfulCommRing.eq_of_sub_eq_zero h)

/-! ## An accepted proof -/

/-- **An accepted proof.** Where the checks pass, the opening being true of a table `T`, every row of `T` holds in `K192` and rows 16 to 31
are the public values; or the coins fell in one of eleven cases. The counts of the reads' and the wires' checks and of `β` are of a
wiring that is `Gate.ok`; those of the wires' check and of `β` are of a table whose fixed blocks are the wiring (`FixedIs`).

| Case | Coin | Theorem |
|---|---|---|
| a false value among true sums | `γ` | `combination_points` |
| a cell that is no digit, hidden | `τ` | `cells_point` |
| a false cells' check that ends true | `z` | `cells_sumcheck` |
| false `wfun`s that combine to the truth | `ν` | `combination_points` |
| a false wires' check that ends true | `r2` | `wires_sumcheck` |
| false reads that combine to the truth | `μ` | `combination_points` |
| a false reads' check that ends true | `s` | `reads_sumcheck` |
| a false row, hidden | `ρ` | `rowsW_point` |
| a false rows' check that ends true | `r` | `rowsW_sumcheck` |
| a public row that differs at `β`, hidden | `ξ` | `pub_point` |
| a false table whose equations all hold at a point | `β` | `beta_pointsW` |
-/
theorem accepted_wired (k nch : Nat) (G : Nat → Gate) (pub : Nat → Limbs) (T : Nat → E) (c : CoinsW E) (p : SentW E)
    (h : AcceptsW k nch pub T c p) :
    Wired k G pub T ∨
    (valuesW nch pub c p ≠ truthsW nch T c ∧ combine c.gamma (valuesW nch pub c p) = combine c.gamma (truthsW nch T c)) ∨
    (¬ Cells T (11 + k) ∧ mle (cellDefect T) c.tau = zero) ∨
    (mle (cellDefect T) c.tau ≠ zero ∧ scRun p.cells (fun _ => 6) [] zero c.z = some (evalMle (cellTerms T c.tau) c.z)) ∨
    ((List.range 4).map p.w ≠ wireTruths G k c ∧ combine c.nu ((List.range 4).map p.w) = combine c.nu (wireTruths G k c)) ∨
    (combine c.nu ((List.range 4).map p.w) ≠ combine c.nu (wireTruths G k c) ∧
      scRun p.wires (fun _ => nch + 1) [] (combine c.nu ((List.range 4).map p.w)) c.r2 = some (evalMle (wireTerms nch T c) c.r2)) ∨
    ((List.range 12).map (fun j => p.rd (j / 3) (j % 3)) ≠ readTruths T G c ∧
      combine c.mu ((List.range 12).map fun j => p.rd (j / 3) (j % 3)) = combine c.mu (readTruths T G c)) ∨
    (combine c.mu ((List.range 12).map fun j => p.rd (j / 3) (j % 3)) ≠ combine c.mu (readTruths T G c) ∧
      scRun p.reads (fun _ => 2) [] (combine c.mu ((List.range 12).map fun j => p.rd (j / 3) (j % 3))) c.s =
        some (evalMle (readTerms T G k c) c.s)) ∨
    ((∃ r, r < 2 ^ k ∧ rowDefectW T G c.beta r ≠ zero) ∧ mle (rowDefectW T G c.beta) c.rho = zero) ∨
    (mle (rowDefectW T G c.beta) c.rho ≠ zero ∧
      scRun p.rows (fun _ => 3) [] zero c.r = some (evalMle (rowTermsW T G c.beta c.rho) c.r)) ∨
    ((∃ j, j < 16 ∧ pubDefect T c.beta pub j ≠ zero) ∧ pubRowsE T c.beta c.xi = pubE c.beta c.xi pub) ∨
    (¬ Wired k G pub T ∧ Cells T (11 + k) ∧ (∀ r, r < 2 ^ k → rowDefectW T G c.beta r = zero) ∧
      ∀ j, j < 16 → pubDefect T c.beta pub j = zero) := by
  by_cases hw : Wired k G pub T
  · exact .inl hw
  refine .inr ?_
  by_cases hv : valuesW nch pub c p = truthsW nch T c
  rotate_left
  · exact .inl ⟨hv, h.opened⟩
  refine .inr ?_
  unfold valuesW truthsW at hv
  obtain ⟨hv1, hpub⟩ := List.append_inj hv (by simp)
  obtain ⟨h12, he⟩ := List.append_inj hv1 rfl
  have hpub' : pubE c.beta c.xi pub = pubRowsE T c.beta c.xi := List.head_eq_of_cons_eq hpub
  simp only [List.cons.injEq, and_true] at h12
  obtain ⟨_, ht, hvv, hq, hh, hkap, hsv, hcp, hcm, hm0, hm1, hm2⟩ := h12
  have hm : ∀ i, i < 3 → p.m i = mle (memAt T c.beta i) c.s
    | 0, _ => hm0
    | 1, _ => hm1
    | 2, _ => hm2
  have he' : ∀ t ch, t < 4 → ch < nch → p.e t ch = mle (eC T c.s t ch) c.r2 := by
    intro t ch ht' hch
    have hlt : ch + nch * t < 4 * nch := by
      have := Nat.mul_le_mul_left nch (show t ≤ 3 by omega)
      omega
    have hi : p.e ((ch + nch * t) / nch) ((ch + nch * t) % nch) =
        mle (eC T c.s ((ch + nch * t) / nch) ((ch + nch * t) % nch)) c.r2 :=
      List.map_inj_left.mp he _ (List.mem_range.mpr hlt)
    rwa [Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hch, Nat.mod_eq_of_lt hch,
      Nat.zero_add] at hi
  by_cases hτ : mle (cellDefect T) c.tau = zero
  rotate_left
  · refine .inr (.inl ⟨hτ, ?_⟩)
    rw [h.cells, ht]
    exact congrArg some (z5_expand _ _).symm
  by_cases hT : Cells T (11 + k)
  rotate_left
  · exact .inl ⟨hT, hτ⟩
  refine .inr (.inr ?_)
  by_cases hwt : (List.range 4).map p.w = wireTruths G k c
  rotate_left
  · by_cases hcw : combine c.nu ((List.range 4).map p.w) = combine c.nu (wireTruths G k c)
    · exact .inl ⟨hwt, hcw⟩
    · refine .inr (.inl ⟨hcw, ?_⟩)
      have hprod : (List.range 4).map (fun t => prodTo (p.e t) nch) =
          (List.range 4).map fun t => prodTo (fun ch => mle (eC T c.s t ch) c.r2) nch :=
        List.map_congr_left fun t ht' => prodTo_congr nch fun ch hch => he' t ch (List.mem_range.mp ht') hch
      rw [h.wires, wireTerms_last, hprod]
  refine .inr (.inr ?_)
  have hw' : ∀ t, t < 4 → p.w t = mle (wfun G k c.r t) c.s := fun t ht' =>
    List.map_inj_left.mp hwt t (List.mem_range.mpr ht')
  by_cases hrd : (List.range 12).map (fun j => p.rd (j / 3) (j % 3)) = readTruths T G c
  rotate_left
  · by_cases hcr : combine c.mu ((List.range 12).map fun j => p.rd (j / 3) (j % 3)) = combine c.mu (readTruths T G c)
    · exact .inl ⟨hrd, hcr⟩
    · refine .inr (.inl ⟨hcr, ?_⟩)
      have hprod : (List.range 12).map (fun j => mul (p.w (j / 3)) (p.m (j % 3))) =
          (List.range 12).map fun j => mul (mle (wfun G k c.r (j / 3)) c.s) (mle (memAt T c.beta (j % 3)) c.s) :=
        List.map_congr_left fun j hj => by
          have hj' := List.mem_range.mp hj
          rw [hw' (j / 3) (by omega), hm (j % 3) (by omega)]
      rw [h.reads, readTerms_last, hprod]
  refine .inr (.inr ?_)
  have hrd' : ∀ t i, t < 4 → i < 3 → p.rd t i = mle (rd T G c.beta t i) c.r := by
    intro t i ht' hi
    have h1 : p.rd ((3 * t + i) / 3) ((3 * t + i) % 3) = mle (rd T G c.beta ((3 * t + i) / 3) ((3 * t + i) % 3)) c.r :=
      List.map_inj_left.mp hrd _ (List.mem_range.mpr (by omega))
    rwa [show (3 * t + i) / 3 = t by omega, show (3 * t + i) % 3 = i by omega] at h1
  by_cases hρ : mle (rowDefectW T G c.beta) c.rho = zero
  rotate_left
  · refine .inr (.inl ⟨hρ, ?_⟩)
    rw [h.rows, rowTermsW_last, hvv, hq, hh, hkap, hsv, hcp, hcm,
      rowForm_congr c.beta (m64E c.beta) (fun i hi => hrd' 0 i (by omega) hi) (fun i hi => hrd' 1 i (by omega) hi)
        (fun i hi => hrd' 2 i (by omega) hi) (fun i hi => hrd' 3 i (by omega) hi)]
  by_cases hrow : ∃ r, r < 2 ^ k ∧ rowDefectW T G c.beta r ≠ zero
  · exact .inl ⟨hrow, hρ⟩
  refine .inr (.inr ?_)
  by_cases hp : ∃ j, j < 16 ∧ pubDefect T c.beta pub j ≠ zero
  · exact .inl ⟨hp, hpub'.symm⟩
  exact .inr ⟨hw, hT, fun r hr' => Classical.byContradiction fun hne => hrow ⟨r, hr', hne⟩,
    fun j hj => Classical.byContradiction fun hne => hp ⟨j, hj, hne⟩⟩

end Wired

#assert_std_axioms rowTermsW_sum rowTermsW_last rowsW_point rowsW_sumcheck readTerms_sum reads_sumcheck wireTerms_sum wires_sumcheck
  pub_point beta_pointsW accepted_wired

end Dsig.LastProof
