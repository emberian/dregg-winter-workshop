-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.Hilbert90TracePackingK192
import Dsig.Verifier.SealCModel
import Dsig.Tactics.FieldAlg
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Crypto.Hilbert90TracePackingSeal` — the batch's one square is one product of the hiding run

Figure 2 of Frigo–Shelat (ePrint 2026/2770) opens the response `A = r + Σ δ_k t_k` and squares it in
the clear. A hiding run of the workshop (`Dsig.Verifier.SealC`) need not open it: `A` is a linear
combination of carried values, so it is a carried value, and `A · A` is one product of the run, with
its padded wire `W`. The acceptance equation (9) with the wire in place of the square,

    W + b + Σ δ_k² (U_k + Z_k + t_k) = 0,

is then one linear fact on carried values (a bank query), and the product check ties `W` to `A · A`.
So `M` trace-zero claims cost the hiding run one product, three bank slots and two bank queries,
whatever `M` is; the trace checks `Tr(U_k) = 0` are on the clear messages `U_k`.

* `sealedAccept`: Figure 2's verifier on the wire: the trace checks and the linear fact above.
* `sealed_square_binds`: when the compiled product check accepts (`SealCModel.check_binds`), both
  factors of product `j` are the carried response, and `sealedAccept` holds of that product's wire,
  then Figure 2's verifier accepts the response with its true square (`blindedAccept`), or the
  product check's challenge `e` is the one value `sealBad` that hides a false product.
* `sealed_batched_hilbert90_one_product`: over both challenges. With a claim of trace one, of the
  pairs `(δ, e)` at most `|S|^(M-1) |T| + |S|^M` are accepted, for a run whose slots, factors, bank,
  product and cross term are any functions of `δ` and whose opened values are any function of `δ`
  and `e` (they are sent after `e`): the batch's count for `δ`, and one `e` for each other `δ`.
* `Trace192.sealed_batch`: over `GF(2^192)` that is `2 (2^192)^M` of `(2^192)^(M+1)` pairs.
* `sealed_batch_complete`: with every claim of trace zero, the honest run (`honestPre`,
  `honestOpened`) satisfies those hypotheses and is accepted at every pair of challenges.

The statement is about the product the batch adds. The other products of a run, its bank fold and the
opening that proves the bank are `SealCModel.check_binds`, `fold_binds` and the opening's theorems;
the mask `r` and the element `b` of Figure 2 stay as the paper has them and may be zero here, since
the response is not opened.
-/

namespace Dsig.Crypto.Hilbert90TracePacking

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.Verifier CommRingOps LawfulCommRing

namespace Seal

section Run

variable {F : Type} [LawfulField F]

/-- The bank slot of product `j`'s wire pad: `base + sends + 3 j`. -/
def wireSlot (env : SealCModel.Env F) (j : Nat) : Nat := (env.w 0).toNat + (env.w 1).toNat + 3 * j

/-- Product `j`'s padded wire under the bank: the product the proof sent plus its pad. -/
def wire (env : SealCModel.Env F) (j : Nat) : F :=
  add (SealCModel.m env 0 j) (env.bank (wireSlot env j))

/-- The one challenge at which a product whose wire is not the product of its factors passes the
product check (`SealCModel.check_binds`): `(b α - X) / (W - a b)`, every term sent or committed
before the challenge is drawn. -/
def sealBad (env : SealCModel.Env F) (j : Nat) : F :=
  mul (sub (mul (env.fac j 1) (env.bank (wireSlot env j + 1)))
      (add (SealCModel.m env 1 j) (env.bank (wireSlot env j + 2))))
    (LawfulField.inv (sub (wire env j) (mul (env.fac j 0) (env.fac j 1))))

/-- The compiled product check accepts the run (`se_seal` at its model, from an empty scratch
list). -/
noncomputable def sealOk (env : SealCModel.Env F) : Bool :=
  (SealC.check (SealCModel.Model env) (⟨[], true⟩ : SealCModel.Tok env)).ok

/-- A run up to the product check's challenge, continued with the challenge `e` and the opened
values `z` (message `2`, which the prover sends after `e`). -/
def runAt (pre : SealCModel.Env F) (e : F) (z : List F) : SealCModel.Env F :=
  { pre with e := e, msg := fun tag => if tag = 2 then z else pre.msg tag }

theorem wire_runAt (pre : SealCModel.Env F) (e : F) (z : List F) (j : Nat) :
    wire (runAt pre e z) j = wire pre j := rfl

theorem sealBad_runAt (pre : SealCModel.Env F) (e : F) (z : List F) (j : Nat) :
    sealBad (runAt pre e z) j = sealBad pre j := rfl

end Run

theorem filter_eq_length_le_one {α : Type} [DecidableEq α] (v : α) : ∀ T : List α, T.Nodup →
    (T.filter fun e => decide (e = v)).length ≤ 1
  | [], _ => Nat.zero_le _
  | a :: T, h => by
    obtain ⟨ha, hT⟩ := List.nodup_cons.mp h
    by_cases hav : a = v
    · have hnil : T.filter (fun e => decide (e = v)) = [] :=
        List.filter_eq_nil_iff.mpr (fun x hx hd => ha (by
          have e : x = a := (of_decide_eq_true hd).trans hav.symm
          rw [← e]
          exact hx))
      rw [List.filter_cons_of_pos (p := fun e => decide (e = v)) (decide_eq_true hav), hnil]
      exact Nat.le_refl 1
    · rw [List.filter_cons_of_neg (p := fun e => decide (e = v))
        (fun hd => hav (of_decide_eq_true hd))]
      exact filter_eq_length_le_one v T hT

theorem length_pairs {α β : Type} (T : List β) : ∀ L : List α,
    (L.flatMap fun δ => T.map fun e => (δ, e)).length = L.length * T.length
  | [] => (Nat.zero_mul _).symm
  | a :: L => by
    rw [List.flatMap_cons, List.length_append, List.length_map, length_pairs T L, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

section Tie

variable {F : Type} [LawfulField F] [DecidableEq F] (K : TraceField F)
include K

/-- The verifier of Figure 2 on the wire of the square: every message `U_k` has trace zero, and
`W + b + Σ δ_k² (U_k + Z_k + t_k) = 0`, a linear fact on the carried values `W`, `b`, `t_k` and the
carried elements that `Z_k` is a linear form in. -/
def sealedAccept (M : Nat) (Z U t : Nat → F) (b : F) (δ : List F) (W : F) : Bool :=
  decide ((∀ k, k < M → K.basis.tr (U k) = false) ∧
    add W (add b (wsum (sqs δ) (fun k => add (add (U k) (Z k)) (t k)) M)) = zero)

/-- **The one square of the batch is one product of the hiding run.** Suppose the compiled product
check accepts a run whose slot arithmetic does not wrap, both factors of its product `j` are the
carried response `A = r + Σ δ_k t_k`, and Figure 2's linear fact holds of that product's wire. Then
Figure 2's verifier accepts `A` with its true square, or the product check's challenge is the one
value `sealBad`. Hypotheses: `hw` by the run's shape; `hok` the product check's verdict; `h0`, `h1`
what the receiver multiplied; `hacc` the trace checks and the bank query. -/
theorem sealed_square_binds (env : SealCModel.Env F) (hw : SealCModel.WordsOk env)
    (hok : sealOk env = true) (j : Nat) (hj : j < (env.w 2).toNat)
    (M : Nat) (Z U t : Nat → F) (r b : F) (δ : List F)
    (h0 : env.fac j 0 = add r (wsum δ t M)) (h1 : env.fac j 1 = add r (wsum δ t M))
    (hacc : sealedAccept K M Z U t b δ (wire env j) = true) :
    blindedAccept K M Z U t r b δ (add r (wsum δ t M)) = true ∨ env.e = sealBad env j := by
  have hb : wire env j = mul (env.fac j 0) (env.fac j 1) ∨ env.e = sealBad env j :=
    SealCModel.check_binds env hw hok j hj
  rcases hb with hW | he
  · left
    obtain ⟨hU, h9⟩ := of_decide_eq_true hacc
    rw [hW, h0, h1] at h9
    unfold blindedAccept
    exact decide_eq_true ⟨hU, rfl, h9⟩
  · exact Or.inr he

/-- The hiding verifier of the batch on a run continued with `e` and the opened values `z`: the
product check accepts, and Figure 2's linear fact holds of product `j`'s wire. -/
noncomputable def sealedRunAccept (M : Nat) (Z U t : Nat → F) (b : F) (pre : SealCModel.Env F)
    (j : Nat) (δ : List F) (e : F) (z : List F) : Bool :=
  sealOk (runAt pre e z) && sealedAccept K M Z U t b δ (wire pre j)

/-- **`M` trace-zero claims cost the hiding run one product.** Fix `M` claims of which claim `k` has
trace one, messages `U`, pads `t`, `r` and `b`. Let the run before the product check's challenge be
any function `pre` of the batch challenge `δ` (its slots, bank, products and cross terms), with
both factors of product `j` the carried response, and let the opened values be any function of `δ`
and `e`. Then of the pairs `(δ, e)` over lists `S`, `T` without repetition, the hiding verifier
accepts at most `|S|^(M-1) |T| + |S|^M` of the `|S|^M |T|`: the `δ` that Figure 2 accepts, and one
`e` for each other `δ`. -/
theorem sealed_batched_hilbert90_one_product (M : Nat) (Z U t : Nat → F) (r b : F) (k : Nat)
    (hk : k < M) (bad : K.basis.tr (Z k) = true) (pre : List F → SealCModel.Env F)
    (opened : List F → F → List F) (j : Nat)
    (hw : ∀ δ, SealCModel.WordsOk (pre δ)) (hj : ∀ δ, j < ((pre δ).w 2).toNat)
    (h0 : ∀ δ, (pre δ).fac j 0 = add r (wsum δ t M))
    (h1 : ∀ δ, (pre δ).fac j 1 = add r (wsum δ t M))
    (S T : List F) (hS : S.Nodup) (hT : T.Nodup) :
    (((tuples S M).flatMap fun δ => T.map fun e => (δ, e)).filter fun p =>
        sealedRunAccept K M Z U t b (pre p.1) j p.1 p.2 (opened p.1 p.2)).length
      ≤ S.length ^ (M - 1) * T.length + S.length ^ M := by
  have inner : ∀ δ : List F,
      ((T.map fun e => (δ, e)).filter fun p : List F × F =>
          sealedRunAccept K M Z U t b (pre p.1) j p.1 p.2 (opened p.1 p.2)).length
        = (T.filter fun e => sealedRunAccept K M Z U t b (pre δ) j δ e (opened δ e)).length := by
    intro δ
    rw [List.filter_map, List.length_map] <;> rfl
  have per : ∀ δ, δ ∈ tuples S M →
      (T.filter fun e => sealedRunAccept K M Z U t b (pre δ) j δ e (opened δ e)).length
        ≤ T.length := fun δ _ => List.length_filter_le _ _
  have perBad : ∀ δ, δ ∈ tuples S M →
      blindedAccept K M Z U t r b δ (add r (wsum δ t M)) = false →
      (T.filter fun e => sealedRunAccept K M Z U t b (pre δ) j δ e (opened δ e)).length * 1
        ≤ 1 := by
    intro δ _ hg
    rw [Nat.mul_one]
    refine Nat.le_trans (length_filter_mono T _ (fun e => decide (e = sealBad (pre δ) j))
      (fun e _ hacc => ?_)) (filter_eq_length_le_one _ T hT)
    have h2 : sealOk (runAt (pre δ) e (opened δ e)) = true ∧
        sealedAccept K M Z U t b δ (wire (pre δ) j) = true := by
      rw [← Bool.and_eq_true]
      exact hacc
    have hsa : sealedAccept K M Z U t b δ (wire (runAt (pre δ) e (opened δ e)) j) = true := by
      rw [wire_runAt]
      exact h2.2
    rcases sealed_square_binds K (runAt (pre δ) e (opened δ e)) (hw δ) h2.1 j (hj δ) M Z U t r b δ
      (h0 δ) (h1 δ) hsa with hgood | he
    · rw [hg] at hgood
      exact absurd hgood (by decide)
    · rw [sealBad_runAt] at he
      exact decide_eq_true he
  rw [length_filter_flatMap, List.map_congr_left (fun δ _ => inner δ)]
  have hs := sum_split (tuples S M)
    (fun δ => blindedAccept K M Z U t r b δ (add r (wsum δ t M)))
    (fun δ => (T.filter fun e => sealedRunAccept K M Z U t b (pre δ) j δ e (opened δ e)).length)
    T.length 1 1 per perBad
  rw [Nat.mul_one, Nat.mul_one, Nat.mul_one, tuples_length_pow] at hs
  exact Nat.le_trans hs (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (frigo_shelat_batched_hilbert90_one_square K M Z U t r b k hk bad
      (fun δ => add r (wsum δ t M)) S hS)) _)

end Tie

/-! ## The honest hiding run -/

section Honest

variable {F : Type} [LawfulField F]

/-- The words of a run with no bank slot before it, no value received and one product. -/
def honestWords : UInt64 → UInt64 := fun i => if i = 2 then 1 else 0

theorem honestWords_0 : (honestWords 0).toNat = 0 := by decide
theorem honestWords_1 : (honestWords 1).toNat = 0 := by decide
theorem honestWords_2 : (honestWords 2).toNat = 1 := by decide

/-- The honest run of the batch's square before the product check's challenge: one product with
both factors the carried response `A`, the product `A · A` under the pad of slot `0`, and the cross
term `A · bank 1` under the pad of slot `2`. -/
def honestPre (A : F) (bank : Nat → F) : SealCModel.Env F where
  w := honestWords
  msg := fun tag =>
    if tag = 0 then [add (mul A A) (bank 0)]
    else if tag = 1 then [add (mul A (bank 1)) (bank 2)]
    else []
  e := zero
  fac := fun _ _ => A
  bank := bank
  q := fun _ => zero

/-- The honest opened value at the challenge `e`: `A e + bank 1`. -/
def honestOpened (A e : F) (bank : Nat → F) : List F := [add (mul A e) (bank 1)]

variable (h2 : ∀ x : F, add x x = zero)
include h2

theorem honest_wire (A : F) (bank : Nat → F) : wire (honestPre A bank) 0 = mul A A := by
  show add (add (mul A A) (bank 0)) (bank 0) = mul A A
  rw [add_assoc, h2, add_zero]

/-- The compiled product check accepts the honest run at every challenge. -/
theorem honest_sealOk (A e : F) (bank : Nat → F) :
    sealOk (runAt (honestPre A bank) e (honestOpened A e bank)) = true := by
  have hw : SealCModel.WordsOk (runAt (honestPre A bank) e (honestOpened A e bank)) := by
    show (honestWords 0).toNat + (honestWords 1).toNat + 3 * (honestWords 2).toNat + 2 < 2 ^ 64
    rw [honestWords_0, honestWords_1, honestWords_2]
    decide
  refine (SealCModel.check_ok hw).mpr (fun j hj => ?_)
  have hj' : j < (honestWords 2).toNat := hj
  rw [honestWords_2] at hj'
  have hj0 : j = 0 := by omega
  subst hj0
  show SealCModel.opensAt (runAt (honestPre A bank) e (honestOpened A e bank))
        ((honestWords 0).toNat + (honestWords 1).toNat) 0 = zero ∧
      SealCModel.tiesAt (runAt (honestPre A bank) e (honestOpened A e bank))
        ((honestWords 0).toNat + (honestWords 1).toNat) 0 = zero
  rw [honestWords_0, honestWords_1]
  constructor
  · show add (add (mul A e) (bank 1)) (add (mul A e) (bank 1)) = zero
    exact h2 _
  · show add (add (mul A (add (mul A e) (bank 1))) (mul (add (add (mul A A) (bank 0)) (bank 0)) e))
        (add (add (mul A (bank 1)) (bank 2)) (bank 2)) = zero
    have id : add (add (mul A (add (mul A e) (bank 1)))
          (mul (add (add (mul A A) (bank 0)) (bank 0)) e))
        (add (add (mul A (bank 1)) (bank 2)) (bank 2))
        = add (add (mul (add (bank 0) (bank 0)) e) (add (bank 2) (bank 2)))
          (add (add (mul (mul A A) e) (mul (mul A A) e))
            (add (mul A (bank 1)) (mul A (bank 1)))) := by
      field_alg
    rw [id]
    simp only [h2, LawfulCommRing.zero_mul]

end Honest

section HonestBatch

variable {F : Type} [LawfulField F] [DecidableEq F] (K : TraceField F)
include K

/-- **The honest hiding batch is accepted.** With every claim of trace zero, the prover of Figure 2
whose response stays carried, with the honest run of its one product, satisfies the hypotheses of
`sealed_batched_hilbert90_one_product` and is accepted at every pair of challenges. -/
theorem sealed_batch_complete (M : Nat) (Z t : Nat → F) (r : F) (bank : Nat → F)
    (hZ : ∀ k, k < M → K.basis.tr (Z k) = false) :
    (∀ δ : List F, SealCModel.WordsOk (honestPre (add r (wsum δ t M)) bank)) ∧
      (∀ δ : List F, 0 < ((honestPre (add r (wsum δ t M)) bank).w 2).toNat) ∧
      (∀ δ : List F, (honestPre (add r (wsum δ t M)) bank).fac 0 0 = add r (wsum δ t M)) ∧
      (∀ δ : List F, (honestPre (add r (wsum δ t M)) bank).fac 0 1 = add r (wsum δ t M)) ∧
      ∀ (δ : List F) (e : F),
        sealedRunAccept K M Z (fun k => add (Z k) (artinSchreier (t k))) t (mul r r)
          (honestPre (add r (wsum δ t M)) bank) 0 δ e
          (honestOpened (add r (wsum δ t M)) e bank) = true := by
  refine ⟨fun δ => ?_, fun δ => ?_, fun _ => rfl, fun _ => rfl, fun δ e => ?_⟩
  · show (honestWords 0).toNat + (honestWords 1).toNat + 3 * (honestWords 2).toNat + 2 < 2 ^ 64
    rw [honestWords_0, honestWords_1, honestWords_2]
    decide
  · show 0 < (honestWords 2).toNat
    rw [honestWords_2]
    decide
  · obtain ⟨hU, _, h9⟩ := of_decide_eq_true
      (frigo_shelat_batched_hilbert90_complete K M Z t r δ hZ)
    unfold sealedRunAccept
    rw [honest_sealOk (addSelf K), Bool.true_and, honest_wire (addSelf K)]
    unfold sealedAccept
    exact decide_eq_true ⟨hU, h9⟩

end HonestBatch

end Seal

namespace Trace192

open Dsig.BinField

/-- **The hiding batch over `GF(2^192)`**: with a claim of trace one, the hiding verifier accepts at
most `2 (2^192)^M` of the `(2^192)^(M+1)` pairs of a batch challenge and a product-check challenge,
for any run as in `Seal.sealed_batched_hilbert90_one_product`. `M` trace-zero claims cost one
product and an error of `2^-191`. -/
theorem sealed_batch (M : Nat) (Z U t : Nat → K192) (r b : K192) (k : Nat) (hk : k < M)
    (bad : tr (Z k) = true) (pre : List K192 → SealCModel.Env K192)
    (opened : List K192 → K192 → List K192) (j : Nat)
    (hw : ∀ δ, SealCModel.WordsOk (pre δ)) (hj : ∀ δ, j < ((pre δ).w 2).toNat)
    (h0 : ∀ δ, (pre δ).fac j 0 = add r (wsum δ t M))
    (h1 : ∀ δ, (pre δ).fac j 1 = add r (wsum δ t M)) :
    (((tuples K192.elems M).flatMap fun δ => K192.elems.map fun e => (δ, e)).filter fun p =>
        Seal.sealedRunAccept field M Z U t b (pre p.1) j p.1 p.2 (opened p.1 p.2)).length
        ≤ 2 * (2 ^ 192) ^ M ∧
      ((tuples K192.elems M).flatMap fun δ => K192.elems.map fun e => (δ, e)).length
        = (2 ^ 192) ^ (M + 1) := by
  have h := Seal.sealed_batched_hilbert90_one_product field M Z U t r b k hk bad pre opened j hw hj
    h0 h1 K192.elems K192.elems K192.nodup_elems K192.nodup_elems
  rw [K192.length_elems] at h
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← Nat.pow_succ] at h
  refine ⟨Nat.le_trans h (Nat.le_of_eq (Nat.two_mul _).symm), ?_⟩
  rw [Seal.length_pairs, tuples_length_pow, K192.length_elems, ← Nat.pow_succ]

end Trace192

#assert_std_axioms Seal.sealed_square_binds Seal.sealed_batched_hilbert90_one_product
  Seal.honest_sealOk Seal.sealed_batch_complete Trace192.sealed_batch

end Dsig.Crypto.Hilbert90TracePacking
