-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.Core
import Dsig.ConcreteSecurity.Whir
import Dsig.Crypto.LiftWhirSound

/-!
# `Dsig.Crypto.WhirProtocol` — the WHIR verifier as a public-coin oracle protocol

The verifier of `crates/dsig-whir/src/verifier.rs` (`verify_rounds_with_round0_inner`,
`verify_rounds_core`) with its transcript replaced by explicit coins and its Merkle trees by the
words they commit to. Everything is over one field `F` (the Rust verifier's `Ext5`; a base-field
value of the first tree is its image in `F`).

**Words.** A word on the `2^d` powers of a generator `w` is a function of the exponent,
`f i` the value at `w^i`. A leaf of the tree of a round that folds `k` variables is the fiber
`{w^(q + s 2^(d-k)) : s < 2^k}` of `q < 2^(d-k)`, and `fold_fiber` of that leaf by the round's `k`
challenges is `foldWs w d rs f q`: one `foldW` per challenge, each halving the domain
(`domain::fold_fiber`: `(a + b) / 2 + r (a - b) / (2 x)` on the pairs `x, -x`).

**Polynomials** are lists of monomial coefficients, of a multilinear polynomial in variables
`0, 1, …` (bit `i` of the index is variable `i`) and equally of the univariate
`c(x) = Σ c_i x^i` (`domain.rs`). `foldC r` binds variable `0` (`sumcheck::fold_coeffs`), `mleC` is
`domain::mle_eval_coeffs`, `powPoint y n` is `domain::pow_point`, `eqEval` is `poly::eq_eval`,
`wsum` is `sumcheck::final_weighted_sum` for any number of unbound variables, `quadStep` is
`dsig_field::sumcheck::quadratic_step`.

**The protocol** is a list of phases (`script`), each a prover message followed by a challenge:

| phase | prover message | challenge |
|---|---|---|
| `ood0` | (the committed word is in the statement) | `ood0` out-of-domain points |
| `gamma0` | the committed word's values at them | `γ`, combining claims and those values |
| `fold i`, once per folded variable of round `i` | `(c0, c2)` of the round polynomial | the variable's challenge |
| `mask` (zero knowledge, round 0) | `μ` | `β` |
| `ood i` (rounds before the last) | the next word | its out-of-domain points |
| `query i` | the next word's values at them (and a proof-of-work nonce) | the proof-of-work word and the fiber indices |
| `gamma i` | (the openings are the words' values) | `γ`, combining the new constraints |
| `final i` (last round) | the final polynomial (and a nonce) | the proof-of-work word and the fiber indices |

`vstep` is the verifier's step on one phase, `whirVerifyAt` its verdict on a whole run.
`Dsig.Crypto.WhirProtocolSound` proves round-by-round soundness of this protocol.

What the model leaves to the layers that compile it: that an accepted Merkle opening shows the
committed word's values (collision-free openings), and that the transcript's draws are these coins.
The proof-of-work word is the `grind` low bits of the word drawn after the nonce
(`check_grinding`); the nonce itself is no part of the model.
-/

namespace Dsig.Crypto.Whir

open Dsig.Piop CommRingOps
open Dsig.ConcreteSecurity (words)
open Dsig.ConcreteSecurity.Whir (groundChallenges)
open Dsig.Crypto.LiftWhir (tuples)

set_option autoImplicit false

/-! ## Polynomials as coefficient lists -/

section Poly

variable {F : Type} [CommRingOps F]

/-- Bind variable `0` at `r`: `c'_j = c_2j + r c_(2j+1)` (`sumcheck::fold_coeffs`). -/
def foldC (r : F) : List F → List F
  | [] => []
  | [a] => [a]
  | a :: b :: rest => add a (mul r b) :: foldC r rest

/-- Bind variables `0, 1, …` at `rs`. -/
def foldCs : List F → List F → List F
  | [], c => c
  | r :: rs, c => foldCs rs (foldC r c)

/-- The multilinear polynomial with monomial coefficients `c` at `pt` (`domain::mle_eval_coeffs`). -/
def mleC (c pt : List F) : F := (foldCs pt c).headD zero

/-- `(y, y^2, y^4, …)`, `n` entries (`domain::pow_point`). -/
def powPoint (y : F) : Nat → List F
  | 0 => []
  | n + 1 => y :: powPoint (mul y y) n

/-- `1 - a - b + a b + a b`, the one-variable factor of `eq`. -/
def eq1 (a b : F) : F := add (add (sub (sub one a) b) (mul a b)) (mul a b)

/-- `eq(a, b)` over the common length (`poly::eq_eval`). -/
def eqEval : List F → List F → F
  | a :: as, b :: bs => mul (eq1 a b) (eqEval as bs)
  | _, _ => one

/-- A weight term `coef · eq(point, ·)` that entered when `offset` variables were bound
(`sumcheck::Term`). -/
structure Term (F : Type) where
  coef : F
  offset : Nat
  point : List F

/-- A term's value on the polynomial `c` of `nv` unbound variables, the bound ones at `rAll`:
`coef · eq(head, rAll[offset..]) · c(tail)`. -/
def termVal (nv : Nat) (rAll c : List F) (t : Term F) : F :=
  mul (mul t.coef (eqEval (t.point.take (t.point.length - nv)) (rAll.drop t.offset)))
    (mleC c (t.point.drop (t.point.length - nv)))

/-- `Σ_t coef_t · eq(head_t, rAll[offset_t..]) · c(tail_t)` (`sumcheck::final_weighted_sum`, with
`nv` for its `final_vars`). -/
def wsum (nv : Nat) (terms : List (Term F)) (rAll c : List F) : F :=
  (terms.map (termVal nv rAll c)).foldr add zero

/-- The next claim of a sum-check round sent as `(c0, c2)`: `h(r)` for
`h = c0 + c1 X + c2 X^2` with `h(0) + h(1) = claim` (`quadratic_step`). -/
def quadStep (claim c0 c2 r : F) : F :=
  add c0 (mul r (add (sub (sub (sub claim c0) c0) c2) (mul r c2)))

/-- The terms of the points `pts` with coefficients `c, c g, c g^2, …`, entering at `offset`. -/
def mkTerms (c g : F) (offset : Nat) : List (List F) → List (Term F)
  | [] => []
  | p :: ps => ⟨c, offset, p⟩ :: mkTerms (mul c g) g offset ps

/-- `c v_0 + c g v_1 + c g^2 v_2 + …`. -/
def combine (c g : F) : List F → F
  | [] => zero
  | v :: vs => add (mul c v) (combine (mul c g) g vs)

/-- A claim's point as a point of the committed polynomial: zeros for the blinding variables
(`verifier::claim_point`). -/
def claimPoint (m : Nat) (z : List F) : List F := z ++ List.replicate (m - z.length) zero

end Poly

/-! ## Words and their folds -/

section Words

variable {F : Type} [LawfulField F]

/-- `1 / 2`. -/
def inv2 : F := LawfulField.inv (add one one : F)

/-- One fold of a word on the `2 h` powers of `w`, to a word on the `h` powers of `w^2`:
`(f(x) + f(-x)) / 2 + r (f(x) - f(-x)) / (2 x)` at `x = w^j`, where `-x = w^(j + h)`. -/
def foldW (w : F) (h : Nat) (r : F) (f : Nat → F) (j : Nat) : F :=
  add (mul inv2 (add (f j) (f (j + h))))
    (mul r (mul (mul inv2 (LawfulField.inv (ringPow w j))) (sub (f j) (f (j + h)))))

/-- The folds of a word on the `2^d` powers of `w` by `rs`, variable `0` first. -/
def foldWs : F → Nat → List F → (Nat → F) → Nat → F
  | _, _, [], f => f
  | w, d, r :: rs, f => foldWs (mul w w) (d - 1) rs (foldW w (2 ^ (d - 1)) r f)

end Words

/-! ## Parameters, statement, messages, coins -/

/-- One WHIR round (`schedule::RoundSpec`): the word on the `2^d` powers of `w` is folded by
`2^k` and queried at `t` fibers; `s` out-of-domain points of the next word. -/
structure Round (F : Type) where
  k : Nat
  d : Nat
  w : F
  t : Nat
  s : Nat

instance {F : Type} [CommRingOps F] : Inhabited (Round F) := ⟨⟨0, 0, zero, 0, 0⟩⟩

/-- The protocol's parameters (`schedule::Schedule`, the fields the verifier reads): `m` variables
of the committed polynomial (`vars`), `n` of a claim's point (`config.num_vars`). -/
structure Params (F : Type) where
  m : Nat
  n : Nat
  rounds : List (Round F)
  ood0 : Nat
  zk : Bool
  grind : Nat
  finalDim : Nat
  maxClaims : Nat

/-- What is opened: the committed word, the mask word committed with it in zero-knowledge mode
(one value per fiber of round `0`), and the claims `(z, v)`. -/
structure Stmt (F : Type) where
  f0 : Nat → F
  mask : Nat → F
  claims : List (List F × F)

/-- A prover message: field elements, and a word when the phase sends one. -/
structure Msg (F : Type) where
  vals : List F
  word : Nat → F

/-- A challenge: field elements, the proof-of-work word, fiber indices. -/
structure Coin (F : Type) where
  fs : List F
  pw : Nat
  qs : List Nat

instance {F : Type} : Inhabited (Coin F) := ⟨⟨[], 0, []⟩⟩

inductive Phase where
  | ood0
  | gamma0
  | fold (i : Nat)
  | mask
  | ood (i : Nat)
  | query (i : Nat)
  | gamma (i : Nat)
  | final (i : Nat)
  deriving DecidableEq, Repr

section Protocol

variable {F : Type}

/-- The phases of round `i` of `last + 1`. -/
def roundScript (zk : Bool) (last i k : Nat) : List Phase :=
  List.replicate k (.fold i) ++ (if zk && i == 0 then [.mask] else [])
    ++ (if i < last then [.ood i, .query i, .gamma i] else [.final i])

def roundsScript (zk : Bool) (last : Nat) : Nat → List Nat → List Phase
  | _, [] => []
  | i, k :: ks => roundScript zk last i k ++ roundsScript zk last (i + 1) ks

/-- The protocol's phases in order. -/
def script (P : Params F) : List Phase :=
  [.ood0, .gamma0] ++ roundsScript P.zk (P.rounds.length - 1) 0 (P.rounds.map (·.k))

variable [LawfulField F]

/-- Round `i`. -/
def Params.rd (P : Params F) (i : Nat) : Round F := P.rounds.getD i default

/-- The fibers of round `i`: `2^(d - k)`. -/
def Params.fibers (P : Params F) (i : Nat) : Nat := 2 ^ ((P.rd i).d - (P.rd i).k)

/-- The point fiber `q` of round `i` folds to: `(w^(2^k))^q` (`domain::fiber_point`). -/
def Params.fiberPoint (P : Params F) (i q : Nat) : F := ringPow (ringPow (P.rd i).w (2 ^ (P.rd i).k)) q

/-- The challenges of a phase, over the field's elements `S`. -/
def chal (S : List F) (P : Params F) : Phase → List (Coin F)
  | .ood0 => (tuples S P.ood0).map fun x => ⟨x, 0, []⟩
  | .gamma0 => S.map fun x => ⟨[x], 0, []⟩
  | .fold _ => S.map fun x => ⟨[x], 0, []⟩
  | .mask => S.map fun x => ⟨[x], 0, []⟩
  | .ood i => (tuples S (P.rd i).s).map fun x => ⟨x, 0, []⟩
  | .query i => (groundChallenges P.grind (words (P.fibers i) (P.rd i).t)).map fun p => ⟨[], p.1, p.2⟩
  | .gamma _ => S.map fun x => ⟨[x], 0, []⟩
  | .final i => (groundChallenges P.grind (words (P.fibers i) (P.rd i).t)).map fun p => ⟨[], p.1, p.2⟩

/-- Insert into a strictly increasing list. -/
def insertU (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertU x ys

/-- The drawn fiber indices, increasing and without repeats (`sample_queries`). -/
def sortDedup (l : List Nat) : List Nat := l.foldr insertU []

/-- The verifier's state between phases. -/
structure VState (F : Type) where
  /-- Every check so far held. -/
  ok : Bool
  terms : List (Term F)
  sigma : F
  /-- Every sum-check challenge so far. -/
  rAll : List F
  /-- The current round's sum-check challenges. -/
  rs : List F
  beta : Option F
  omegas : List F
  oodAns : List F
  qs : List Nat
  /-- The current round's word. -/
  word : Nat → F
  /-- The next round's word, once sent. -/
  next : Nat → F
  final : List F

/-- The value the verifier computes for fiber `q` of round `i` from its opened leaf: the fold of
the fiber by the round's challenges, plus `β` times the leaf's mask value in the zero-knowledge
first round (`verifier::fold_opened`). -/
def virt (P : Params F) (x : Stmt F) (i : Nat) (st : VState F) (q : Nat) : F :=
  let v := foldWs (P.rd i).w (P.rd i).d st.rs st.word q
  if P.zk = true ∧ i = 0 then
    match st.beta with
    | some b => add v (mul b (x.mask q))
    | none => v
  else v

variable [DecidableEq F]

/-- The claims are well formed (`WhirError::Claims`). -/
def claimsOk (P : Params F) (x : Stmt F) : Bool :=
  decide (0 < x.claims.length) && decide (x.claims.length ≤ P.maxClaims)
    && x.claims.all fun cl => decide (cl.1.length = P.n)

def VState.init (P : Params F) (x : Stmt F) : VState F :=
  { ok := claimsOk P x, terms := [], sigma := zero, rAll := [], rs := [], beta := none, omegas := [],
    oodAns := [], qs := [], word := x.f0, next := fun _ => zero, final := [] }

/-- The verifier's step on one phase: the message `m`, then the challenge `c`. -/
def vstep (P : Params F) (x : Stmt F) (st : VState F) (ph : Phase) (m : Msg F) (c : Coin F) : VState F :=
  match ph with
  | .ood0 => { st with omegas := c.fs }
  | .gamma0 =>
    let g := c.fs.headD zero
    let pts := x.claims.map (fun cl => claimPoint P.m cl.1) ++ st.omegas.map (fun y => powPoint y P.m)
    { st with
      ok := st.ok && decide (m.vals.length = P.ood0) && decide (st.omegas.length = P.ood0)
      terms := mkTerms one g 0 pts
      sigma := combine one g (x.claims.map (·.2) ++ m.vals)
      omegas := [] }
  | .fold _ =>
    let r := c.fs.headD zero
    { st with
      ok := st.ok && decide (m.vals.length = 2)
      sigma := quadStep st.sigma (m.vals.getD 0 zero) (m.vals.getD 1 zero) r
      rs := st.rs ++ [r]
      rAll := st.rAll ++ [r] }
  | .mask =>
    let b := c.fs.headD zero
    { st with
      ok := st.ok && decide (m.vals.length = 1)
      sigma := add st.sigma (mul b (m.vals.headD zero))
      beta := some b }
  | .ood _ => { st with next := m.word, omegas := c.fs }
  | .query i =>
    { st with
      ok := st.ok && decide (m.vals.length = (P.rd i).s) && decide (st.omegas.length = (P.rd i).s)
        && decide (c.pw = 0)
      oodAns := m.vals
      qs := sortDedup c.qs }
  | .gamma i =>
    let g := c.fs.headD zero
    let off := st.rAll.length
    let pts := (st.omegas ++ st.qs.map (P.fiberPoint i)).map fun y => powPoint y (P.m - off)
    { st with
      terms := st.terms ++ mkTerms g g off pts
      sigma := add st.sigma (combine g g (st.oodAns ++ st.qs.map (virt P x i st)))
      word := st.next
      rs := []
      beta := none
      omegas := []
      oodAns := []
      qs := [] }
  | .final i =>
    { st with
      ok := st.ok && decide (m.vals.length = P.finalDim) && decide (c.pw = 0)
        && (sortDedup c.qs).all fun q => decide (virt P x i st q = UniPoly.evalCoeffs m.vals (P.fiberPoint i q))
      final := m.vals }

/-- The verifier's state after a run of phases. -/
def vrun (P : Params F) (x : Stmt F) : VState F → List Phase → List (Msg F × Coin F) → VState F
  | st, ph :: phs, (m, c) :: tr => vrun P x (vstep P x st ph m c) phs tr
  | st, _, _ => st

/-- The last check: the final polynomial under the weights is the claim (`WhirError::FinalClaim`). -/
def finalOk (P : Params F) (st : VState F) : Bool :=
  st.ok && decide (wsum (P.m - st.rAll.length) st.terms st.rAll st.final = st.sigma)

/-- **The verifier.** It accepts the messages and coins `tr`, one pair per phase. -/
def whirVerifyAt (P : Params F) (x : Stmt F) (tr : List (Msg F × Coin F)) : Bool :=
  decide (tr.length = (script P).length) && finalOk P (vrun P x (VState.init P x) (script P) tr)

end Protocol

end Dsig.Crypto.Whir
