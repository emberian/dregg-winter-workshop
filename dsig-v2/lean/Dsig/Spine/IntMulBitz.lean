import Dsig.Spine.IntMulExponent
import Dsig.Spine.PrimeField

/-!
# `Dsig.Spine.IntMulBitz` — the integer facts under a BitZ front for the multiplier

A design step towards protocol v4 of `dsig_slab::intmul::IntMulCo` (the prototype is
`dsig-slab/src/intmul/bitz_proto.rs`; design notes `~/.dww-xbus/bjmul/design-p2.md`): the rows'
products are argued over a prime field `F_q` by a zero-check, and only a LINEAR form in the rows'
bits reaches the exponent of a generator `g` of order `M`, with public bases. These are the three
integer facts that chain needs, independent of the sum-checks that produce its claims:

* `SumRow.exact_mod`: a row whose two sides stay below `q` holds over the naturals when it holds
  modulo `q` (every 64 x 64 row with `q > 2^128`, as `SumRow.exact` is for the order);
* `leafProd_npow`: a product tree over leaves `sel(bit_y, g^(e_y))` with public exponents is
  `g` to the sum of the selected exponents, so a column's root is `g^(A_j)` for its partial sum
  `A_j = sum_y e_y bit_y`;
* `query_of_columns`: if every column's root equals `g^(T_j)` for the sent `T_j`, both exponents
  below `M`, and the sent sums satisfy `sum_j c_j T_j = u (mod q)`, then the partial sums do
  (`A_j = T_j` by `npow_inj_of_lt`), which is the integer query of the zero-check's claims;
* `q_prime`: the prototype's fixed prime `q = 2^176 - 233` is prime (a Pocklington chain checked
  by the kernel, `Dsig.Sidecar.Prime.check_sound`), and every 64 x 64 row's sides stay below it.
-/

namespace Dsig.Spine.IntMulBitz

open Dsig.Piop Dsig.Piop.Twist Dsig.BinField CommRingOps LawfulCommRing
open Dsig.Spine.IntMulExponent
open Dsig.Compiler.SlabSum

set_option autoImplicit false

/-! ## Exact rows modulo a prime above both sides -/

/-- Two naturals below `q` with the same residue are equal. -/
theorem eq_of_mod_eq_of_lt {q u v : Nat} (hu : u < q) (hv : v < q) (h : u % q = v % q) : u = v := by
  rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h

/-- **A row holds over the naturals when it holds modulo a modulus above both of its sides.**
`hl`, `hr` are closed terms for a concrete shape (`by decide`), as in `SumRow.exact`. -/
theorem SumRow.exact_mod {row : SumRow} {w : Nat → BitVec 64} {q : Nat} (hl : prodsMax row.prods < q)
    (hr : linsMax row.lins < q) (h : prodsVal w row.prods % q = linsVal w row.lins % q) :
    prodsVal w row.prods = linsVal w row.lins :=
  eq_of_mod_eq_of_lt (Nat.lt_of_le_of_lt (prodsVal_le w row.prods) hl)
    (Nat.lt_of_le_of_lt (linsVal_le w row.lins) hr) h

/-! ## A column's root -/

/-- The sum of the exponents `e y` over the leaves `y < n` whose bit is set. -/
def selSum (bit : Nat → Bool) (e : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => selSum bit e n + (if bit n then e n else 0)

section Ring

variable {R : Type} [LawfulCommRing R]

/-- **A product tree over public bases is `g` to the selected exponents' sum.** -/
theorem leafProd_npow (g : R) (bit : Nat → Bool) (e : Nat → Nat) :
    ∀ n, leafProd bit (fun y => npow g (e y)) n = npow g (selSum bit e n)
  | 0 => rfl
  | n + 1 => by
    show mul (leafProd bit (fun y => npow g (e y)) n) (sel (bit n) (npow g (e n)))
      = npow g (selSum bit e n + (if bit n then e n else 0))
    rw [leafProd_npow g bit e n, npow_add]
    unfold sel
    cases bit n
    · show mul (npow g (selSum bit e n)) one = mul (npow g (selSum bit e n)) one
      rfl
    · rfl

end Ring

/-! ## The integer query from the columns -/

/-- `sum_{j < C} c j * t j` over the naturals. -/
def wsum (c t : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => wsum c t n + c n * t n

theorem wsum_congr {c a t : Nat → Nat} : ∀ {C : Nat}, (∀ j, j < C → a j = t j) → wsum c a C = wsum c t C
  | 0, _ => rfl
  | C + 1, h => by
    rw [wsum, wsum, wsum_congr (fun j hj => h j (by omega)), h C (by omega)]

section Domain

variable {R : Type} [LawfulIntegralDomain R]

/-- **The columns give the integer query.** Column `j`'s root is `g` to its partial sum `A j`
(`leafProd_npow`); if it equals `g^(T j)` for the sent `T j`, both below the order `M` of `g`, and
the sent sums satisfy the receiver's check `sum_j c j * T j = u (mod q)`, then the partial sums
satisfy it: `sum_j c j * A j = u (mod q)`. Hypotheses: `h` by the generator's order certificate;
`hA` by the shape (`A j < 2^r q <= M`), `hT` by the receiver's range check on what it read. -/
theorem query_of_columns {g : R} {M q u C : Nat} (h : HasOrder g M) (c A T : Nat → Nat)
    (hA : ∀ j, j < C → A j < M) (hT : ∀ j, j < C → T j < M)
    (hroot : ∀ j, j < C → npow g (A j) = npow g (T j))
    (hsum : wsum c T C % q = u % q) : wsum c A C % q = u % q := by
  rwa [wsum_congr (fun j hj => npow_inj_of_lt h (hA j hj) (hT j hj) (hroot j hj))]

end Domain

/-! ## The fixed prime -/

/-- The prototype's prime `2^176 - 233` (`dsig_slab::intmul::bitz_proto`'s `Q`). -/
def q : Nat := 2 ^ 176 - 233

/-- Its certificate: `q - 1 = 2 * 19 * 100390812696683 * 25107395873362030653452226162419112763`,
the last factor alone above `sqrt q`, each prime by Pocklington over an earlier entry. -/
def qCert : Dsig.Sidecar.Prime.Cert where
  n := q
  chain := [
    .trial 743,
    .trial 443,
    .pock 346923047 2 [(743, 1), (443, 1)],
    .trial 673,
    .trial 47,
    .pock 4048769 2 [(673, 1), (47, 1)],
    .pock 31739402406753630086760110993 2 [(346923047, 1), (4048769, 1)],
    .pock 2348715778099768626420248213483 2 [(31739402406753630086760110993, 1)],
    .pock 597795139841953110796481575295693161 2 [(2348715778099768626420248213483, 1)],
    .pock 25107395873362030653452226162419112763 2 [(597795139841953110796481575295693161, 1)],
    .pock q 2 [(25107395873362030653452226162419112763, 1)]]

theorem q_prime : Dsig.Sidecar.Prime.IsPrime q :=
  Dsig.Sidecar.Prime.check_sound (c := qCert) (by decide +kernel)

/-- `Z / q` is the integral domain of the front's sum-checks (`Dsig.Spine.PrimeField.PField q`). -/
instance : Dsig.Spine.PrimeField.PrimeModulus q := ⟨q_prime⟩

/-- Both sides of a `64 x 64 -> 128` row stay below `q`, so a row modulo `q` is the row. -/
theorem word_row_exact {a b c : List Nat} {w : Nat → BitVec 64} (ha : a.length = 1) (hb : b.length = 1)
    (hc : c.length = 2) (h : prodsVal w (SumRow.product a b c).prods % q = linsVal w (SumRow.product a b c).lins % q) :
    prodsVal w (SumRow.product a b c).prods = linsVal w (SumRow.product a b c).lins := by
  apply SumRow.exact_mod _ _ h
  · simp only [SumRow.product, prodsMax, ha, hb]; decide
  · simp only [SumRow.product, linsMax, hc]; decide

/-! ## The zero-check's residual over `F_q` -/

section Residual

open Dsig.Spine.PrimeField

variable {p : Nat} [PrimeModulus p]

/-- A row's product side as the zero-check's tables give it over `Z/p`: `sum_k w_k A_k B_k`, each
factor the residue of its value. -/
def prodsQ (w : Nat → BitVec 64) : List ProdTerm → PField p
  | [] => PField.ofNat 0
  | t :: ts => CommRingOps.add (CommRingOps.mul (PField.ofNat t.weight)
      (CommRingOps.mul (PField.ofNat (t.a.val w)) (PField.ofNat (t.b.val w)))) (prodsQ w ts)

/-- A row's linear side over `Z/p`: `sum_j w_j C_j`. -/
def linsQ (w : Nat → BitVec 64) : List LinTerm → PField p
  | [] => PField.ofNat 0
  | t :: ts => CommRingOps.add (CommRingOps.mul (PField.ofNat t.weight) (PField.ofNat (t.run.val w))) (linsQ w ts)

theorem prodsQ_eq (w : Nat → BitVec 64) : ∀ ts : List ProdTerm, (prodsQ w ts : PField p) = PField.ofNat (prodsVal w ts)
  | [] => rfl
  | t :: ts => by rw [prodsQ, prodsQ_eq w ts, prodsVal_cons, PField.ofNat_add, PField.ofNat_mul, PField.ofNat_mul]

theorem linsQ_eq (w : Nat → BitVec 64) : ∀ ts : List LinTerm, (linsQ w ts : PField p) = PField.ofNat (linsVal w ts)
  | [] => rfl
  | t :: ts => by rw [linsQ, linsQ_eq w ts, linsVal_cons, PField.ofNat_add, PField.ofNat_mul]

/-- **A row is its zero-check residual vanishing.** The residual `sum_k w_k A_k B_k - sum_j w_j C_j`
over `Z/p` of a row whose two sides stay below `p` is zero exactly when the row holds over the
naturals: the zero-check's table vanishes on every row exactly when every row holds. Hypotheses:
`hl`, `hr` closed terms for a concrete shape (`by decide`), as in `SumRow.exact_mod`. -/
theorem residual_zero_iff {row : SumRow} {w : Nat → BitVec 64} (hl : prodsMax row.prods < p)
    (hr : linsMax row.lins < p) :
    CommRingOps.sub (prodsQ w row.prods : PField p) (linsQ w row.lins) = CommRingOps.zero
      ↔ prodsVal w row.prods = linsVal w row.lins := by
  rw [LawfulIntegralDomain.sub_eq_zero_iff, prodsQ_eq, linsQ_eq, PField.ofNat_eq_iff]
  exact ⟨SumRow.exact_mod hl hr, fun h => by rw [h]⟩

end Residual

end Dsig.Spine.IntMulBitz

#assert_std_axioms Dsig.Spine.IntMulBitz.SumRow.exact_mod Dsig.Spine.IntMulBitz.leafProd_npow
  Dsig.Spine.IntMulBitz.query_of_columns Dsig.Spine.IntMulBitz.q_prime Dsig.Spine.IntMulBitz.word_row_exact
  Dsig.Spine.IntMulBitz.residual_zero_iff
