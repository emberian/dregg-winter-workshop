-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3ExitProgram
import Dsig.Piop.TwistOneBit
import Dsig.Piop.TwistZeroCheck
import Dsig.Tactics.FieldAlg
import Dsig.Tactics.StdAxioms

/-!
# The wiring measurement of the hiding theorem, defined from the prover

`P3Hiding.s03_tape` states hiding at one fixed tape for maps `embed`, `H`, `W`
and a column certificate accepted by `P3Privacy.RankColumns.check`. Nothing
instantiates it yet. This module defines the first of those maps from the
prover and states what the rest of the instance needs.

**`W`, the free wiring fields.** At a fixed tape the wiring prover
(`p3_native_wire::prove_terms`) runs the product sumcheck of the weights
`P.weight u g e` (one per logical table bit) against the committed table `z`
(two XOR shares, the share in the low index bit, as `NativePaymentSound.logical`
reads it). `wirePacket` is that prover's message after each prefix of the
wiring coins: first the share round, one field, `Σ_i w i * z (2 i)`; then one
round per bit and word variable, the value at zero and the leading
coefficient. `fields` lists what it sends along the coins, and
`s03Wire`/`exitWire` keep the fields the packet carries before the last
round's determined pair (S03 43, ExitP 39). Two theorems tie the definition
to the protocol:
* `wire_add`: the sent fields are additive in the table, so over GF(2^192)
  `W` is XOR-linear in the table bits (`Maps.wXor`), for every weight table
  and every tape.
* `honest`: started from the claim `Σ_i w i * logical z i`, the verifier's own
  round function `NativePaymentSound.run` driven by these packets ends at
  `mle w v.tail * mle z v`, the product `closeAt` compares. So `wirePacket`
  is a strategy the wiring check accepts, not a model chosen for the proof.

**What the instance still needs** (the next steps, in order):
1. `H`, the opening measurement: the readings the opening sends of the table
   at fixed coins. At the screen's split they are the ring-switch tensor and
   bit rows, each out-of-domain answer and each row opened before the low
   fold (`p3_native_hiding::high`), each a product of a high factor and the
   low fold equality: `H z = (row ⊗ eq(low coins)) · z` per row. Defined as a
   list of such readings it is additive by the same argument as `wire_add`.
2. `embed`: spare logical words and mask fields into the table, the identity
   on the coordinates the certificate moves.
3. The certificate in the screen's own shape. The Rust screen proves rank
   facts through kernel vectors `D` (one per vector, 512 high positions) and
   low corrections `E` (per block, the free lanes after the first fold
   group): a generator column is `D ⊗ E`, and `H (D ⊗ E) = 0` holds when
   `row · D = 0` for every high row and the first fold kills `E`. A checker
   over that compact form (`D`, the free lanes, and the solved coefficients)
   evaluates `W` on `D ⊗ unit` columns by `wire_add` and is linear in size,
   unlike `RankColumns.check` over all 2^23 table bits.
4. The theorem that the compact checker's acceptance gives
   `RankColumns.check` (and so `Maps`) at that tape, and a compiled checker
   the Rust screen calls with its certificate. Then `s03_tape` has an
   instance at every tape the screen accepts.
-/
namespace Dreggference.Evm.P3HidingMaps
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dreggference.Evm.NativePaymentSound Dreggference.Evm.P3Linear

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The value at zero of one product round over `2^(k+1)` entries. -/
def low (a b : Nat → R) (k : Nat) : R := sumTo (fun j => mul (a (2*j)) (b (2*j))) (2^k)

/-- The leading coefficient of one product round, as `p3_native_wire::message`
computes it. -/
def lead (a b : Nat → R) (k : Nat) : R :=
  sumTo (fun j => mul (add (a (2*j)) (a (2*j+1))) (add (b (2*j)) (b (2*j+1)))) (2^k)

/-- The product rounds of `Σ_j a j * b j` over `k` variables, after the coins
already bound. -/
def roundPacket (a b : Nat → R) : Nat → List R → Packet R
  | k+1, [] => ⟨low a b k, [lead a b k]⟩
  | k+1, t :: ts => roundPacket (foldLow a t) (foldLow b t) k ts
  | 0, _ => ⟨zero, []⟩

/-- The wiring prover's packet after the wiring coins `p`: the share round,
then the product rounds of the weights against the share-folded table. -/
def wirePacket (w z : Nat → R) (n : Nat) : List R → Packet R
  | [] => ⟨sumTo (fun i => mul (w i) (z (2*i))) (2^n), []⟩
  | s :: ts => roundPacket w (foldLow z s) n ts

/-- The fields a packet stream sends along the coins `ts` after the prefix `pref`. -/
def fields (f : List R → Packet R) : List R → List R → List R
  | _, [] => []
  | pref, t :: ts => ((f pref).c0 :: (f pref).hi) ++ fields f (pref ++ [t]) ts

/-- S03's free wiring fields at a tape: the first 43 of 45. -/
def s03Wire (basis : Nat → R) (pub : List (BitVec 64)) (u : List R) (g e : R)
    (v : List R) (z : Nat → R) : List R :=
  (fields (wirePacket ((P3S03Program.system basis pub).program.weight u g e) z 22) [] v).take 43

/-- ExitP's free wiring fields at a tape: the first 39 of 41. -/
def exitWire (basis : Nat → R) (pub : List (BitVec 64)) (u : List R) (g e : R)
    (v : List R) (z : Nat → R) : List R :=
  (fields (wirePacket ((P3ExitProgram.system basis pub).program.weight u g e) z 20) [] v).take 39

/-! ## Additivity in the table -/

/-- Two packets of the same shape, added field by field. -/
def Packet.plus (p q : Packet R) : Packet R := ⟨add p.c0 q.c0, List.zipWith add p.hi q.hi⟩

omit [DecidableEq R] in
private theorem low_add (a b b' : Nat → R) (k : Nat) :
    low a (fun j => add (b j) (b' j)) k = add (low a b k) (low a b' k) := by
  simp only [low, left_distrib, sumTo_add]

omit [DecidableEq R] in
private theorem lead_add (a b b' : Nat → R) (k : Nat) :
    lead a (fun j => add (b j) (b' j)) k = add (lead a b k) (lead a b' k) := by
  simp only [lead]
  rw [← sumTo_add]
  apply sumTo_congr
  intro j _
  rw [add_add_add_comm (b (2*j)), left_distrib]

omit [DecidableEq R] in
theorem roundPacket_add : ∀ (k : Nat) (a b b' : Nat → R) (ts : List R),
    roundPacket a (fun j => add (b j) (b' j)) k ts =
      Packet.plus (roundPacket a b k ts) (roundPacket a b' k ts)
  | 0, _, _, _, _ => by simp [roundPacket, Packet.plus, add_zero]
  | k+1, a, b, b', [] => by simp [roundPacket, Packet.plus, low_add, lead_add]
  | k+1, a, b, b', t :: ts => by
    simp only [roundPacket]
    rw [foldLow_add]
    exact roundPacket_add k _ _ _ ts

omit [DecidableEq R] in
theorem wirePacket_add (w z z' : Nat → R) (n : Nat) (p : List R) :
    wirePacket w (fun i => add (z i) (z' i)) n p =
      Packet.plus (wirePacket w z n p) (wirePacket w z' n p) := by
  cases p with
  | nil => simp [wirePacket, Packet.plus, left_distrib, sumTo_add]
  | cons s ts =>
    simp only [wirePacket]
    rw [foldLow_add]
    exact roundPacket_add n _ _ _ ts

omit [DecidableEq R] in
theorem roundPacket_hi_length : ∀ (k : Nat) (a b b' : Nat → R) (ts : List R),
    (roundPacket a b k ts).hi.length = (roundPacket a b' k ts).hi.length
  | 0, _, _, _, _ => rfl
  | _+1, _, _, _, [] => rfl
  | k+1, _, _, _, _ :: ts => roundPacket_hi_length k _ _ _ ts

omit [DecidableEq R] in
theorem wirePacket_hi_length (w z z' : Nat → R) (n : Nat) (p : List R) :
    (wirePacket w z n p).hi.length = (wirePacket w z' n p).hi.length := by
  cases p with
  | nil => rfl
  | cons s ts => exact roundPacket_hi_length n _ _ _ ts

omit [DecidableEq R] in
private theorem fields_plus (f g h : List R → Packet R)
    (hf : ∀ p, h p = Packet.plus (f p) (g p))
    (len : ∀ p, (f p).hi.length = (g p).hi.length) :
    ∀ (ts pref : List R), fields h pref ts = List.zipWith add (fields f pref ts) (fields g pref ts)
  | [], _ => rfl
  | t :: ts, pref => by
    simp only [fields, hf pref, Packet.plus, List.cons_append, List.zipWith_cons_cons]
    rw [List.zipWith_append (by simp [len pref]), fields_plus f g h hf len ts]

omit [DecidableEq R] in
/-- **The sent wiring fields are additive in the committed table**, for every
weight table and every tape. -/
theorem wire_add (w z z' : Nat → R) (n : Nat) (v : List R) :
    fields (wirePacket w (fun i => add (z i) (z' i)) n) [] v =
      List.zipWith add (fields (wirePacket w z n) [] v) (fields (wirePacket w z' n) [] v) :=
  fields_plus _ _ _ (wirePacket_add w z z' n) (wirePacket_hi_length w z z' n) v []

omit [DecidableEq R] in
theorem s03Wire_add (basis : Nat → R) (pub : List (BitVec 64)) (u : List R) (g e : R)
    (v : List R) (z z' : Nat → R) :
    s03Wire basis pub u g e v (fun i => add (z i) (z' i)) =
      List.zipWith add (s03Wire basis pub u g e v z) (s03Wire basis pub u g e v z') := by
  simp only [s03Wire, wire_add, List.take_zipWith]

omit [DecidableEq R] in
theorem exitWire_add (basis : Nat → R) (pub : List (BitVec 64)) (u : List R) (g e : R)
    (v : List R) (z z' : Nat → R) :
    exitWire basis pub u g e v (fun i => add (z i) (z' i)) =
      List.zipWith add (exitWire basis pub u g e v z) (exitWire basis pub u g e v z') := by
  simp only [exitWire, wire_add, List.take_zipWith]

/-! ## The verifier accepts these messages -/

omit [DecidableEq R] in
private theorem neg_char2 (two : ∀ x : R, add x x = zero) (x : R) : neg x = x := by
  apply add_left_cancel (a := x)
  rw [add_right_neg, two]

omit [DecidableEq R] in
private theorem sub_char2 (two : ∀ x : R, add x x = zero) (x y : R) : sub x y = add x y := by
  rw [sub_eq_add_neg, neg_char2 two]

omit [DecidableEq R] in
/-- One product round: the verifier's polynomial through the two sent fields
and the claim, at the coin, is the next claim. -/
private theorem round_step (two : ∀ x : R, add x x = zero) (a b : Nat → R) (k : Nat) (t : R) :
    (expand ⟨low a b k, [lead a b k]⟩ (sumTo (fun j => mul (a j) (b j)) (2^(k+1)))).eval t =
      sumTo (fun j => mul (foldLow a t j) (foldLow b t j)) (2^k) := by
  have point (j : Nat) : mul (foldLow a t j) (foldLow b t j) =
      add (mul (a (2*j)) (b (2*j)))
        (mul t (add (add (add (mul (a (2*j)) (b (2*j))) (mul (a (2*j+1)) (b (2*j+1))))
            (mul (add (a (2*j)) (a (2*j+1))) (add (b (2*j)) (b (2*j+1)))))
          (mul t (mul (add (a (2*j)) (a (2*j+1))) (add (b (2*j)) (b (2*j+1))))))) := by
    simp only [foldLow, sub_char2 two]
    have e : add (mul (a (2*j)) (b (2*j)))
        (mul t (add (add (add (mul (a (2*j)) (b (2*j))) (mul (a (2*j+1)) (b (2*j+1))))
            (mul (add (a (2*j)) (a (2*j+1))) (add (b (2*j)) (b (2*j+1)))))
          (mul t (mul (add (a (2*j)) (a (2*j+1))) (add (b (2*j)) (b (2*j+1))))))) =
        add (mul (add (a (2*j)) (mul t (add (a (2*j+1)) (a (2*j)))))
            (add (b (2*j)) (mul t (add (b (2*j+1)) (b (2*j))))))
          (add (mul t (mul (a (2*j+1)) (b (2*j+1)))) (mul t (mul (a (2*j+1)) (b (2*j+1))))) := by
      field_alg
    rw [e, two, add_zero]
  rw [sumTo_congr _ (fun j _ => point j)]
  simp only [sumTo_add, sumTo_mul_left]
  rw [Nat.pow_succ, Nat.mul_comm, sumTo_double]
  simp only [expand, UniPoly.eval, UniPoly.evalCoeffs, low, lead, mul_zero, add_zero]

omit [DecidableEq R] in
private theorem run_rounds (two : ∀ x : R, add x x = zero) :
    ∀ (k : Nat) (a b : Nat → R) (f : List R → Packet R) (pref ts : List R),
      (∀ p, f (pref ++ p) = roundPacket a b k p) → ts.length = k →
      run f pref (sumTo (fun j => mul (a j) (b j)) (2^k)) ts = mul (foldAll a ts 0) (foldAll b ts 0)
  | 0, a, b, f, pref, [], _, _ => by simp [run, sumTo, foldAll, zero_add]
  | k+1, a, b, f, pref, t :: ts, hf, hl => by
    have here : f pref = ⟨low a b k, [lead a b k]⟩ := by simpa [roundPacket] using hf []
    rw [run, here, round_step two]
    exact run_rounds two k (foldLow a t) (foldLow b t) f (pref ++ [t]) ts
      (fun p => by rw [List.append_assoc, hf]; rfl) (by simpa using hl)

omit [DecidableEq R] in
/-- **The wiring check accepts these messages.** From the claim
`Σ_i w i * logical z i`, the verifier's round function driven by `wirePacket`
ends at the product `closeAt` compares with `mle (dup w).tab v * mle z v`. -/
theorem honest (two : ∀ x : R, add x x = zero) (w z : Nat → R) (n : Nat) (v : List R)
    (hv : v.length = n + 1) :
    run (wirePacket w z n) [] (sumTo (fun i => mul (w i) (logical z i)) (2^n)) v =
      mul (mle w v.tail) (mle z v) := by
  obtain ⟨s, ts, rfl⟩ : ∃ s ts, v = s :: ts := by
    cases v with
    | nil => simp at hv
    | cons s ts => exact ⟨s, ts, rfl⟩
  have first : (expand (wirePacket w z n []) (sumTo (fun i => mul (w i) (logical z i)) (2^n))).eval s =
      sumTo (fun i => mul (w i) (foldLow z s i)) (2^n) := by
    simp only [wirePacket, expand, UniPoly.eval, UniPoly.evalCoeffs, logical, foldLow,
      sub_char2 two, mul_zero, add_zero]
    rw [← sumTo_mul_left, ← sumTo_add]
    apply sumTo_congr
    intro i _
    field_alg
  rw [run, first]
  exact run_rounds two n w (foldLow z s) _ [s] ts (fun p => rfl) (by simpa using hv)

end Dreggference.Evm.P3HidingMaps

#assert_std_axioms Dreggference.Evm.P3HidingMaps.wire_add
#assert_std_axioms Dreggference.Evm.P3HidingMaps.s03Wire_add
#assert_std_axioms Dreggference.Evm.P3HidingMaps.exitWire_add
#assert_std_axioms Dreggference.Evm.P3HidingMaps.honest
