-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.WhirProtocol

/-!
# `Dsig.Crypto.WhirProtocolKat` — the verifier of `WhirProtocol` on runs of an honest prover

`honestRun` is the prover of `crates/dsig-whir/src/prover.rs` on the model's own terms: it holds
the polynomial's coefficients, answers every out-of-domain point with the polynomial's value,
sends each round polynomial of the sum-check, the mask claim, the codeword of the folded
polynomial as the next word, and at last the folded coefficients. The checks below run
`whirVerifyAt` over `F_p`, `p = 2^61 - 2^54 + 1`, on small parameters: two rounds, with and without
the zero-knowledge mask, with proof of work. It accepts the honest runs, and refuses each of them
after one change: a claim's value, a round polynomial, an out-of-domain value, the next word at one
point, the final polynomial, a proof-of-work word that is not zero, a message of the wrong length.
-/

namespace Dsig.Crypto.Whir.Kat

open Dsig.Piop CommRingOps UniPoly Dsig.Crypto.Whir

set_option autoImplicit false

abbrev K := Fp61

def two : K := add one one

/-- `x^(2^n)`. -/
def sqN (x : K) : Nat → K
  | 0 => x
  | n + 1 => sqN (mul x x) n

/-- A generator of the group of `2^d` elements. -/
def gen (d : Nat) : K := sqN (Fp61.ofNat p61Root2Pow54) (54 - d)

/-- `a + z b` on coefficient lists, the shorter one padded. -/
def linPad (a : List K) (z : K) (b : List K) : List K :=
  (List.range (max a.length b.length)).map fun i => add (a.getD i zero) (mul z (b.getD i zero))

/-- The honest prover's message in a phase, and its polynomial after the phase's challenge. -/
def honestMsg (P : Params K) (R : List K) (st : VState K) (cur : List K) (ph : Phase) (c : Coin K) :
    Msg K × List K :=
  let nv := P.m - st.rAll.length
  let noWord : Nat → K := fun _ => zero
  match ph with
  | .ood0 => (⟨[], noWord⟩, cur)
  | .gamma0 => (⟨st.omegas.map (evalCoeffs cur), noWord⟩, cur)
  | .fold _ =>
    let h : K → K := fun X => wsum (nv - 1) st.terms (st.rAll ++ [X]) (foldC X cur)
    let c0 := h zero
    let c2 := mul inv2 (add (sub (h two) (mul two (h one))) (h zero))
    (⟨[c0, c2], noWord⟩, foldC (c.fs.headD zero) cur)
  | .mask => (⟨[wsum nv st.terms st.rAll R], noWord⟩, linPad cur (c.fs.headD zero) R)
  | .ood i => (⟨[], fun j => evalCoeffs cur (ringPow (P.rd (i + 1)).w j)⟩, cur)
  | .query _ => (⟨st.omegas.map (evalCoeffs cur), noWord⟩, cur)
  | .gamma _ => (⟨[], noWord⟩, cur)
  | .final _ => (⟨cur, noWord⟩, cur)

def honestRun (P : Params K) (x : Stmt K) (R : List K) :
    VState K → List K → List Phase → List (Coin K) → List (Msg K × Coin K)
  | st, cur, ph :: phs, c :: cs =>
    let mc := honestMsg P R st cur ph c
    (mc.1, c) :: honestRun P x R (vstep P x st ph mc.1 c) mc.2 phs cs
  | _, _, _, _ => []

def k (n : Nat) : K := Fp61.ofNat n

/-- The statement an honest prover with coefficients `c` and mask `R` opens at `z`. -/
def stmtOf (P : Params K) (c R z : List K) : Stmt K :=
  { f0 := fun j => evalCoeffs c (ringPow (P.rd 0).w j)
    mask := fun q => evalCoeffs R (P.fiberPoint 0 q)
    claims := [(z, mleC c (claimPoint P.m z)), (z.map (mul (k 3)), mleC c (claimPoint P.m (z.map (mul (k 3)))))] }

def run (P : Params K) (c R z : List K) (coins : List (Coin K)) : List (Msg K × Coin K) :=
  honestRun P (stmtOf P c R z) R (VState.init P (stmtOf P c R z)) c (script P) coins

def fc (x : Nat) : Coin K := ⟨[k x], 0, []⟩

/-! ## Two rounds, no mask: 16 coefficients on 32 points folded by 4, then 4 on 16 folded by 2 -/

def P1 : Params K :=
  { m := 4, n := 4, rounds := [⟨2, 5, gen 5, 3, 1⟩, ⟨1, 4, gen 4, 2, 0⟩], ood0 := 1, zk := false, grind := 2,
    finalDim := 2, maxClaims := 4 }

def c1 : List K := (List.range 16).map fun i => k (7 * i * i + 3 * i + 11)
def z1 : List K := [k 5, k 9, k 2, k 14]

def coins1 : List (Coin K) :=
  [⟨[k 101], 0, []⟩, fc 23, fc 31, fc 37, ⟨[k 41], 0, []⟩, ⟨[], 0, [6, 1, 6]⟩, fc 43, fc 47, ⟨[], 0, [5, 0]⟩]

#guard (script P1).length = coins1.length
#guard whirVerifyAt P1 (stmtOf P1 c1 [] z1) (run P1 c1 [] z1 coins1)

/-- The same run with message `i` replaced. -/
def withMsg (tr : List (Msg K × Coin K)) (i : Nat) (f : Msg K → Msg K) : List (Msg K × Coin K) :=
  tr.zipIdx.map fun (mc, j) => if j = i then (f mc.1, mc.2) else mc

def bump (i : Nat) (m : Msg K) : Msg K :=
  { m with vals := m.vals.zipIdx.map fun (v, j) => if j = i then add v one else v }

-- a claim's value, a round polynomial, both out-of-domain values, the next word, the final polynomial
#guard !whirVerifyAt P1 { stmtOf P1 c1 [] z1 with claims := [(z1, k 1)] } (run P1 c1 [] z1 coins1)
#guard !whirVerifyAt P1 (stmtOf P1 c1 [] z1) (withMsg (run P1 c1 [] z1 coins1) 2 (bump 0))
#guard !whirVerifyAt P1 (stmtOf P1 c1 [] z1) (withMsg (run P1 c1 [] z1 coins1) 3 (bump 1))
#guard !whirVerifyAt P1 (stmtOf P1 c1 [] z1) (withMsg (run P1 c1 [] z1 coins1) 1 (bump 0))
#guard !whirVerifyAt P1 (stmtOf P1 c1 [] z1) (withMsg (run P1 c1 [] z1 coins1) 5 (bump 0))
#guard !whirVerifyAt P1 (stmtOf P1 c1 [] z1)
  (withMsg (run P1 c1 [] z1 coins1) 4 fun m => { m with word := fun j => if j = 13 then add (m.word j) one else m.word j })
#guard !whirVerifyAt P1 (stmtOf P1 c1 [] z1) (withMsg (run P1 c1 [] z1 coins1) 8 (bump 1))
-- a message of the wrong length, a proof-of-work word that is not zero, a run cut short
#guard !whirVerifyAt P1 (stmtOf P1 c1 [] z1)
  (withMsg (run P1 c1 [] z1 coins1) 8 fun m => { m with vals := m.vals ++ [zero] })
#guard !whirVerifyAt P1 (stmtOf P1 c1 [] z1)
  (run P1 c1 [] z1 (coins1.zipIdx.map fun (c, j) => if j = 5 then { c with pw := 1 } else c))
#guard !whirVerifyAt P1 (stmtOf P1 c1 [] z1) ((run P1 c1 [] z1 coins1).dropLast)
-- the last round's queries `[5, 0]` read the next word at `5, 13, 0, 8`: a change elsewhere is not noticed by this run
#guard whirVerifyAt P1 (stmtOf P1 c1 [] z1)
  (withMsg (run P1 c1 [] z1 coins1) 4 fun m => { m with word := fun j => if j = 3 then add (m.word j) one else m.word j })

/-! ## The mask: 12 coefficients (8 of the table and 4 blinding) in 4 variables, claims in 3 -/

def P2 : Params K :=
  { m := 4, n := 3, rounds := [⟨2, 5, gen 5, 3, 1⟩, ⟨1, 4, gen 4, 2, 0⟩], ood0 := 2, zk := true, grind := 0,
    finalDim := 2, maxClaims := 4 }

def c2 : List K := (List.range 12).map fun i => k (5 * i * i + i + 2)
def R2 : List K := [k 77, k 78, k 79]
def z2 : List K := [k 5, k 9, k 2]

def coins2 : List (Coin K) :=
  [⟨[k 101, k 103], 0, []⟩, fc 23, fc 31, fc 37, fc 53, ⟨[k 41], 0, []⟩, ⟨[], 0, [7, 2, 4]⟩, fc 43, fc 47,
   ⟨[], 0, [1, 3]⟩]

#guard (script P2).length = coins2.length
#guard whirVerifyAt P2 (stmtOf P2 c2 R2 z2) (run P2 c2 R2 z2 coins2)
-- the mask claim, the mask word at a queried fiber
#guard !whirVerifyAt P2 (stmtOf P2 c2 R2 z2) (withMsg (run P2 c2 R2 z2 coins2) 4 (bump 0))
#guard !whirVerifyAt P2
  { stmtOf P2 c2 R2 z2 with mask := fun q => if q = 2 then zero else (stmtOf P2 c2 R2 z2).mask q }
  (run P2 c2 R2 z2 coins2)

/-! ## One round with the mask: the final polynomial is checked against the masked fold -/

def P3 : Params K :=
  { m := 4, n := 3, rounds := [⟨2, 5, gen 5, 4, 0⟩], ood0 := 2, zk := true, grind := 3,
    finalDim := 3, maxClaims := 4 }

def coins3 : List (Coin K) := [⟨[k 101, k 103], 0, []⟩, fc 23, fc 31, fc 37, fc 53, ⟨[], 0, [7, 0, 7, 5]⟩]

#guard (script P3).length = coins3.length
#guard whirVerifyAt P3 (stmtOf P3 c2 R2 z2) (run P3 c2 R2 z2 coins3)
#guard !whirVerifyAt P3 (stmtOf P3 c2 R2 z2) (withMsg (run P3 c2 R2 z2 coins3) 5 (bump 2))

end Dsig.Crypto.Whir.Kat
