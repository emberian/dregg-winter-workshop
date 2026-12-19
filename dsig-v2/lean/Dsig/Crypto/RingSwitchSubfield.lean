import Dsig.BinField.ChallengeField
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Crypto.RingSwitchSubfield`

What the ring switch of `crates/dsig-binfield/src/zk_bitpcs.rs` certifies when the committed
symbols are not lifted `GF(2^64)` words. The same ring switch closes the two table regions of the
composed bridge (`crates/dsig-ring-switch/src/bitz_bridge/zk.rs`).

The hiding opening commits a packed bit table as symbols `P(y)` of the challenge field
`F = GF2_64[Y]/(m)` (`Dsig.BinField.ChallengeField`: `GF(2^320)` for the strict tiers, `GF(2^192)`
for Everyday80), and the commitment does not force `P(y)` into the subfield `A = GF(2^64)`. The
ring switch draws `α` after the lanes and checks one linear query:

```text
σ(α) = Σ_{k < N} α^k r_k   =   Σ_y P(y) φ_α(e_y),        φ_α(e) = Σ_{k < N} [bit_k e] α^k,
```

with `N = F.bits`, `e_y = eq(z_hi, y)`, and `r_k` the prover's row `k`: the 64-bit word whose bit
`u` is bit `k` of lane `u`, lifted to `F`. So every `r_k` is in `A` by construction (the Rust
builds `ck` as a `u64`). The right side is the polynomial in `α` with coefficients
`Q_k = Σ_y [bit_k e_y] P(y)` (`query_eq_sigma_row`).

* `rows_of_projection`: if `r_k = Q_k` for every `k` and every `r_k` is fixed by an additive
  retraction `π` onto the subfield, then `r_k` is row `k` of the table `π ∘ P`. Nothing about
  `P(y)` itself is assumed.
* `ring_switch_sound_projection`: for any symbols `P` and any rows fixed by `π`, either the rows
  are those of `π ∘ P`, or fewer than `N` elements of any duplicate-free list of challenges pass the
  check (Schwartz–Zippel, `Dsig.Piop.schwartzZippel_roots_le_deg`).
* In `K m` (any modulus over `GF2_64`, the model of the Rust extension elements), `π = proj` keeps
  the `Y^0` coefficient (`proj_add`, `proj_zero`), and its fixed points are exactly the images of
  `GF2_64` (`proj_fixed_iff`, the Rust `from_gf64`); over a challenge field `F`,
  `ring_switch_sound` bounds the passing challenges by `F.bits - 1` of the `2^F.bits`: `319` of
  `2^320` at `bin320`, `191` of `2^192` at `bin192`.

So a prover that commits symbols outside the subfield either has its lanes match the bit table
`E(u, y) = bit_u(limb_0(P(y)))`, which is then the table the opening certifies (the lane-to-row
transposition is the honest ring-switch identity, tested in Rust by
`ring_query_at_matches_the_packed_table`), or is rejected except for at most `F.bits - 1` values of
`α`. The extractor `limb_0` is fixed before any challenge, so the certified table does not depend
on the claim point. The extracted table is binary by construction: booleanity is not a separate
check.

Falsifier: `falsifier_rows_outside_subfield_pass`. Rows outside the subfield (which the Rust verifier
cannot form) match a non-subfield symbol at every `α` while differing from the projected table's
row: the subfield membership of the rows is what forces the projection.
-/

namespace Dsig.Crypto.RingSwitchSubfield

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing UniPoly

section Generic

variable {R : Type}

/-- The coefficient list `[c 0, …, c (n - 1)]`. -/
def cl : Nat → (Nat → R) → List R
  | 0, _ => []
  | n + 1, c => c 0 :: cl n (fun k => c (k + 1))

theorem length_cl : ∀ (n : Nat) (c : Nat → R), (cl n c).length = n
  | 0, _ => rfl
  | n + 1, c => by rw [cl, List.length_cons, length_cl n]

theorem mem_cl : ∀ (n : Nat) (c : Nat → R) (x : R), x ∈ cl n c → ∃ k, k < n ∧ c k = x
  | 0, _, _, h => by simp [cl] at h
  | n + 1, c, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, Nat.succ_pos n, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := mem_cl n _ x h
      exact ⟨k + 1, by omega, rfl⟩

theorem mem_cl_of_lt : ∀ (n : Nat) (c : Nat → R) (k : Nat), k < n → c k ∈ cl n c
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, c, 0, _ => List.mem_cons_self
  | n + 1, c, k + 1, h => List.mem_cons_of_mem _ (mem_cl_of_lt n (fun j => c (j + 1)) k (by omega))

theorem cl_congr : ∀ (n : Nat) (f g : Nat → R), (∀ k, k < n → f k = g k) → cl n f = cl n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show f 0 :: cl n _ = g 0 :: cl n _
    rw [h 0 (Nat.succ_pos n), cl_congr n _ _ fun k hk => h (k + 1) (by omega)]

variable [LawfulIntegralDomain R]

theorem addCoeffs_cl : ∀ (n : Nat) (f g : Nat → R),
    addCoeffs (cl n f) (cl n g) = cl n (fun k => add (f k) (g k))
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show add (f 0) (g 0) :: addCoeffs (cl n _) (cl n _) = _
    rw [addCoeffs_cl n]; rfl

theorem subCoeffs_cl : ∀ (n : Nat) (f g : Nat → R),
    subCoeffs (cl n f) (cl n g) = cl n (fun k => sub (f k) (g k))
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show sub (f 0) (g 0) :: subCoeffs (cl n _) (cl n _) = _
    rw [subCoeffs_cl n]; rfl

theorem map_mul_cl : ∀ (n : Nat) (s : R) (f : Nat → R),
    (cl n f).map (mul s) = cl n (fun k => mul s (f k))
  | 0, _, _ => rfl
  | n + 1, s, f => by
    show mul s (f 0) :: (cl n _).map (mul s) = _
    rw [map_mul_cl n]; rfl

/-- `Σ_{i < n} f i`. -/
def rsum : Nat → (Nat → R) → R
  | 0, _ => zero
  | n + 1, f => add (rsum n f) (f n)

/-- `[b]` as a ring element. -/
def ind (b : Bool) : R := if b then one else zero

/-- `φ_α(e) = Σ_{k < N} [bit_k e] α^k` for the element whose bit `k` is `bits k`. -/
def phi (N : Nat) (bits : Nat → Bool) (α : R) : R := evalCoeffs (cl N fun k => ind (bits k)) α

/-- The ring switch's linear query on `Y` committed symbols `P` at `α`: `Σ_y P(y) φ_α(e_y)`,
where `b k y` is bit `k` of `e_y`. -/
def query (N Y : Nat) (b : Nat → Nat → Bool) (P : Nat → R) (α : R) : R :=
  rsum Y fun y => mul (P y) (phi N (fun k => b k y) α)

/-- Row `k` of the committed symbols: `Σ_y [bit_k e_y] P(y)`. For lifted packed words it is the
lifted word whose bit `u` is bit `k` of lane `u`. -/
def row (Y : Nat) (b : Nat → Nat → Bool) (P : Nat → R) (k : Nat) : R :=
  rsum Y fun y => mul (ind (b k y)) (P y)

/-- The value `σ(α) = Σ_{k < N} α^k r_k` the verifier forms from the prover's rows `r`. -/
def sigma (N : Nat) (r : Nat → R) (α : R) : R := evalCoeffs (cl N r) α

/-- The linear query is the polynomial in `α` whose coefficients are the rows of `P`. -/
theorem query_eq_sigma_row (N : Nat) (b : Nat → Nat → Bool) (P : Nat → R) (α : R) :
    ∀ Y : Nat, query N Y b P α = sigma N (row Y b P) α
  | 0 => by
    show zero = evalCoeffs (cl N fun _ => zero) α
    refine (evalCoeffs_eq_zero_of_all_zero α _ fun c hc => ?_).symm
    obtain ⟨_, _, rfl⟩ := mem_cl N _ c hc
    rfl
  | Y + 1 => by
    show add (query N Y b P α) (mul (P Y) (phi N (fun k => b k Y) α)) =
      evalCoeffs (cl N fun k => add (row Y b P k) (mul (ind (b k Y)) (P Y))) α
    rw [← addCoeffs_cl, evalCoeffs_add, query_eq_sigma_row N b P α Y]
    congr 1
    rw [cl_congr N _ (fun k => mul (P Y) (ind (b k Y))) fun k _ => mul_comm _ _, ← map_mul_cl,
      evalCoeffs_scale]
    rfl

section Projection

variable (π : R → R) (hadd : ∀ a c : R, π (add a c) = add (π a) (π c)) (hzero : π zero = zero)
include hadd hzero

omit hadd in
theorem proj_ind_mul (bit : Bool) (x : R) : π (mul (ind bit) x) = mul (ind bit) (π x) := by
  cases bit
  · show π (mul zero x) = mul zero (π x)
    rw [zero_mul, zero_mul, hzero]
  · show π (mul one x) = mul one (π x)
    rw [one_mul, one_mul]

theorem proj_rsum (f : Nat → R) : ∀ n : Nat, π (rsum n f) = rsum n (fun i => π (f i))
  | 0 => hzero
  | n + 1 => by
    show π (add (rsum n f) (f n)) = add (rsum n _) (π (f n))
    rw [hadd, proj_rsum f n]

/-- **Rows in the subfield are rows of the projected table.** If the prover's rows equal the
committed symbols' rows and each is fixed by the retraction `π`, they are the rows of `π ∘ P`,
whatever `P` holds outside the subfield. -/
theorem rows_of_projection (Y N : Nat) (b : Nat → Nat → Bool) (P r : Nat → R)
    (hr : ∀ k, k < N → π (r k) = r k) (heq : ∀ k, k < N → r k = row Y b P k) :
    ∀ k, k < N → r k = row Y b (fun y => π (P y)) k := by
  intro k hk
  rw [← hr k hk, heq k hk, row, proj_rsum π hadd hzero]
  exact congrArg (rsum Y) (funext fun y => proj_ind_mul π hzero _ _)

/-- **The ring switch certifies the projected table.** For any committed symbols `P` and any
prover rows fixed by `π` (the Rust rows are packed `u64` words), either the rows are those of
`π ∘ P`, or fewer than `N` challenges of any duplicate-free list pass the check
`σ(α) = Σ_y P(y) φ_α(e_y)`. -/
theorem ring_switch_sound_projection [DecidableEq R] (N Y : Nat) (b : Nat → Nat → Bool)
    (P r : Nat → R) (hr : ∀ k, k < N → π (r k) = r k) (S : List R) (hS : S.Nodup) :
    (∀ k, k < N → r k = row Y b (fun y => π (P y)) k) ∨
      (S.filter fun α => decide (sigma N r α = query N Y b P α)).length + 1 ≤ N := by
  by_cases h : ∀ k, k < N → r k = row Y b P k
  · exact Or.inl (rows_of_projection π hadd hzero Y N b P r hr h)
  · refine Or.inr ?_
    have ⟨k, hk, hne⟩ : ∃ k, k < N ∧ r k ≠ row Y b P k :=
      Classical.byContradiction fun hn => h fun k hk =>
        Classical.byContradiction fun hk' => hn ⟨k, hk, hk'⟩
    let p : UniPoly R := ⟨cl N fun k => sub (r k) (row Y b P k)⟩
    have heval : ∀ α, p.eval α = sub (sigma N r α) (query N Y b P α) := fun α => by
      rw [query_eq_sigma_row]
      show evalCoeffs (cl N fun k => sub (r k) (row Y b P k)) α = _
      rw [← subCoeffs_cl, evalCoeffs_sub]; rfl
    have hlen : p.coeffs.length ≤ (N - 1) + 1 := by
      show (cl N _).length ≤ _; rw [length_cl]; omega
    have hnz : ∃ c ∈ p.coeffs, c ≠ zero :=
      ⟨_, mem_cl_of_lt N _ k hk, fun h0 => hne ((LawfulIntegralDomain.sub_eq_zero_iff _ _).mp h0)⟩
    have hsz := schwartzZippel_roots_le_deg (N - 1) p S hS hlen hnz
    have hf : (S.filter fun α => decide (sigma N r α = query N Y b P α)) =
        S.filter fun α => decide (p.eval α = zero) :=
      List.filter_congr fun α _ => by
        rw [heval, decide_eq_decide]; exact (LawfulIntegralDomain.sub_eq_zero_iff _ _).symm
    rw [hf]; omega

end Projection

end Generic

/-! ## In `K m` over `GF(2^64)`, and over a challenge field -/

section Limb0

open Dsig.BinField

variable {m : Modulus GF2_64}

/-- The model of `from_gf64`: `c` in the `Y^0` coefficient of `K m` (limb `0`), the other
`deg m - 1` coefficients zero. -/
def ofLimb0 (c : GF2_64) : K m :=
  ⟨c :: List.replicate (m.low.length - 1) zero, by
    rw [List.length_cons, List.length_replicate]; have := m.pos; omega⟩

/-- The `GF(2^64)`-linear retraction onto the subfield: keep the `Y^0` coefficient (`limb 0` of the
Rust element). -/
def proj (a : K m) : K m := ofLimb0 (a.1.headD zero)

theorem coeff_ofLimb0 (c : GF2_64) : ∀ n : Nat,
    coeff (ofLimb0 c : K m).1 n = if n = 0 then c else zero
  | 0 => rfl
  | n + 1 => coeff_replicate_zero _ n

theorem headD_padd : ∀ p q : List GF2_64, (padd p q).headD zero = add (p.headD zero) (q.headD zero)
  | [], q => by simp only [padd, List.headD]; rw [zero_add]
  | a :: p, [] => by simp only [padd, List.headD]; rw [add_zero]
  | a :: p, b :: q => rfl

theorem proj_add (a c : K m) : proj (add a c) = add (proj a) (proj c) := by
  apply K.ext
  refine eq_of_peq_of_length_eq ((proj (add a c)).2.trans (add (proj a) (proj c)).2.symm) fun n => ?_
  show coeff (proj (add a c)).1 n = coeff (padd (proj a).1 (proj c).1) n
  rw [coeff_padd]
  simp only [proj, coeff_ofLimb0]
  split
  · exact headD_padd a.1 c.1
  · rw [add_zero]

theorem proj_zero : proj (zero : K m) = zero := by
  apply K.ext
  show (List.replicate m.low.length zero).headD zero :: List.replicate (m.low.length - 1) zero =
    List.replicate m.low.length zero
  obtain ⟨n, hn⟩ : ∃ n, m.low.length = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos m.pos).symm⟩
  rw [hn]; rfl

/-- The fixed points of `proj` are exactly the lifted `GF(2^64)` elements. -/
theorem proj_fixed_iff (x : K m) : proj x = x ↔ ∃ c, x = ofLimb0 c :=
  ⟨fun h => ⟨_, h.symm⟩, fun ⟨c, hc⟩ => by subst hc; rfl⟩

end Limb0

section Field

open Dsig.BinField

/-- **The ring switch over a challenge field.** For any `F`-valued symbols `P` and prover rows
that are lifted `GF(2^64)` words, either the rows are those of the limb-0 table, or at most
`bits - 1` of the `2^bits` challenges `α` pass (the check is a polynomial of degree below `bits`
in `α`). -/
theorem ring_switch_sound (F : ChallengeField) (Y : Nat) (b : Nat → Nat → Bool) (P : Nat → F.E)
    (c : Nat → GF2_64) :
    (∀ k, k < F.bits → ofLimb0 (c k) = row Y b (fun y => proj (P y)) k) ∨
      (F.elems.filter fun α =>
        decide (sigma F.bits (fun k => ofLimb0 (c k)) α = query F.bits Y b P α)).length
        ≤ F.bits - 1 := by
  rcases ring_switch_sound_projection proj proj_add proj_zero F.bits Y b P (fun k => ofLimb0 (c k))
      (fun k _ => (proj_fixed_iff _).mpr ⟨c k, rfl⟩) F.elems F.nodup_elems with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

/-- At `bin320` the ring switch is the statement over `GF(2^320)`: rows of `320` bits, at most
`319` of the `2^320` challenges. -/
example (Y : Nat) (b : Nat → Nat → Bool) (P : Nat → BinExt320) (c : Nat → GF2_64) :
    (∀ k, k < 320 → ofLimb0 (c k) = row Y b (fun y => proj (P y)) k) ∨
      (BinExt320.elems.filter fun α =>
        decide (sigma 320 (fun k => ofLimb0 (c k)) α = query 320 Y b P α)).length ≤ 319 :=
  ring_switch_sound bin320 Y b P c

/-- At `bin192`: rows of `192` bits, at most `191` of the `2^192` challenges. -/
example (Y : Nat) (b : Nat → Nat → Bool) (P : Nat → K192) (c : Nat → GF2_64) :
    (∀ k, k < 192 → ofLimb0 (c k) = row Y b (fun y => proj (P y)) k) ∨
      (K192.elems.filter fun α =>
        decide (sigma 192 (fun k => ofLimb0 (c k)) α = query 192 Y b P α)).length ≤ 191 :=
  ring_switch_sound bin192 Y b P c

/-- **Falsifier: rows outside the subfield.** With one symbol `P = Y` (not a lifted word) and the row
`r = Y`, the check passes at every `α`, yet `r` is not the projected table's row (`proj Y = 0`).
The Rust verifier cannot send such a row: it packs each row into a `u64`. -/
theorem falsifier_rows_outside_subfield_pass :
    let P : Nat → BinExt320 := fun _ => BinExt320.ofWords 0 1 0 0 0
    let b : Nat → Nat → Bool := fun _ _ => true
    (∀ α, sigma 1 (fun _ => P 0) α = query 1 1 b P α) ∧ proj (P 0) ≠ P 0 ∧
      P 0 ≠ row 1 b (fun y => proj (P y)) 0 := by
  intro P b
  have hrow : ∀ Q : Nat → BinExt320, row 1 b Q 0 = Q 0 := fun Q => by
    show add zero (mul one (Q 0)) = Q 0
    rw [zero_add, one_mul]
  refine ⟨fun α => ?_, by decide, ?_⟩
  · rw [query_eq_sigma_row]
    exact congrArg (fun x => evalCoeffs [x] α) (hrow P).symm
  · rw [hrow]; decide

end Field

#assert_std_axioms ring_switch_sound proj_add proj_zero proj_fixed_iff coeff_ofLimb0
  falsifier_rows_outside_subfield_pass

end Dsig.Crypto.RingSwitchSubfield
