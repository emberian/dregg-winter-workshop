import PanZk.Zkvm.ShaOrder
import PanZk.Zkvm.BinExtVole

/-! # `PanZk.Zkvm.VoleQsRbr` — the round-by-round errors of VOLE-in-the-head, from the parameters

`crates/panzk-voleith` derives three challenges by Fiat-Shamir: `chall1` (the consistency hash's
key), `chall2` (the batching vector `χ`) and `chall3` (`Δ`, with `w` grinding bits). The QROM
envelope charges `t² ε` for each round (Grover makes that tight), so 128-bit security at
`t = 2^64` quantum queries needs each round's round-by-round error at most `2^-264.35`
(`dsig-whir`'s `required_rbr_bits`); the QROM parameter sets ask for `2^-265`. This file proves
each round's error from the parameters, as a count over the round's challenge space:

* `delta_round_sha256` / `delta_round_sha256_binExt320`: if the block the commitment holds does not
  compress to the claimed digest and the batched defect is nonzero, at most `2^(nΔ + w - B)` of the
  `2^(nΔ + w)` third challenges are accepted (`voleqs_sha256`: three distinct accepted keys would
  prove the digest). On `BinExt320`, `hemb` is discharged by `BinExtVole.embBinExt320_inj`.
* `chi_round_sha256` / `chi_round_sha256_binExt320`: in the same situation, some constraint `j`
  fails, fixed before `χ`, and for every value of the other coordinates at most `|F| / 2^B` values
  of `χ j` cancel the batched defect. On `BinExt320`, `BinExt320.elems` discharges all universe
  hypotheses.
* `kos_round` / `kos_round_voleHash`: for a set `S` of at most `2^nΔ` openings fixed before
  `chall1`, at most `|keys| / 2^B` hash keys make three openings with distinct `Δ` that are not
  collinear look collinear (FAEST v3 Lemma 10.26, union-bounded over ordered triples); and for
  every other key, `kos_line` / `kos_line_voleHash`: the openings that pass the consistency check
  lie on one line `q = v + Δ u`. On `BinExt320`, `BinExtVole.voleHashExt` formalizes the exact
  key-vector extension `H q = Σ_c VoleHash(Q_c) ⊗ basis(c)` (`voleHashExt_tensor_eq`) and
  discharges `hadd`, `hsmul`, and `huniv` (`voleHashExt_add`, `voleHashExt_smul`,
  `voleHashExt_univ`).

`Params.ok` is the same three inequalities as Rust `Params::check` (`rbr_bits`).

The row order of `shaCircuit` is `ShaOrder.shaCircuit_ordered`, so these theorems take no
order hypothesis.

**Model boundaries (external cryptographic assumptions, not proved here).**

* The QROM envelope itself (FAEST v3 Theorem 10.46, `[CDHZ25]`): from per-round errors to a
  bound on a quantum adversary's success. `B = 265` is chosen against `dsig-whir`'s instance of
  it (`eps <= 2^-264.35`).
* The link from `kos_line`'s line (`u` in `F`) to `voleqs_sha256`'s `hcorr` (`u` a bit vector):
  it holds because each column of the verifier's keys is a bit vector reconstructed from the GGM
  leaves, whose commitments the ROM extractor reads; the PRG, the extraction and that structure
  are not formalised.
-/

namespace PanZk.Zkvm.VoleQsRbr

open PanZk.Zkvm.XorAnd PanZk.Zkvm.Sha256XorAnd PanZk.Zkvm.VoleQs PanZk.Zkvm.ShaOrder
open PanZk.Zkvm.BinExtVole Dsig.BinField
open Dsig.Emit.RealCrypto (sha256Compress)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- A parameter set as `Params::check` reads it: `nΔ = Σ k_i` bits of `Δ`, `w` grinding bits,
`r` hash rows, a MAC field of `fieldBits` bits, and the target `B` bits per round. -/
structure Params where
  nΔ : Nat
  w : Nat
  r : Nat
  fieldBits : Nat
  B : Nat

/-- The three round bounds: `2 · 2^-(nΔ + w) ≤ 2^-B`, `2^-fieldBits ≤ 2^-B`, and
`(2^nΔ)^3 · 2^-(fieldBits · r) ≤ 2^-B`; and `Δ` fits in the field. -/
def Params.ok (p : Params) : Bool :=
  decide (p.B + 1 ≤ p.nΔ + p.w) && decide (p.B ≤ p.fieldBits) && decide (3 * p.nΔ + p.B ≤ p.fieldBits * p.r) &&
    decide (p.nΔ ≤ p.fieldBits)

/-- Rust `Params::qrom_s` (and `qrom_f`, which differs only in how `nΔ` splits into trees). -/
def qromS : Params := ⟨250, 16, 4, 320, 265⟩
/-- Rust `Params::faest_128s`, classical level. -/
def faest128s : Params := ⟨121, 7, 2, 320, 127⟩
/-- Rust `Params::faest_128f`, classical level. -/
def faest128f : Params := ⟨120, 8, 2, 320, 127⟩

theorem qromS_ok : qromS.ok = true := by decide
theorem faest128s_ok : faest128s.ok = true := by decide
theorem faest128f_ok : faest128f.ok = true := by decide

/-- The shipped FAEST-128s with its old 144-bit hash (one row of a 128-bit field, truncated)
does not meet its own classical consistency round. -/
theorem faest128s_old_hash_not_ok : (⟨121, 7, 1, 144, 127⟩ : Params).ok = false := by decide
/-- FAEST-128s's `nΔ + w = 128` is a classical set: at the QROM target it fails. -/
theorem faest128s_not_qrom : ({ faest128s with r := 4, B := 265 } : Params).ok = false := by decide

theorem Params.ok_delta {p : Params} (hp : p.ok = true) : p.B + 1 ≤ p.nΔ + p.w := by
  simp only [Params.ok, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.1.1
theorem Params.ok_chi {p : Params} (hp : p.ok = true) : p.B ≤ p.fieldBits := by
  simp only [Params.ok, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.1.2
theorem Params.ok_kos {p : Params} (hp : p.ok = true) : 3 * p.nΔ + p.B ≤ p.fieldBits * p.r := by
  simp only [Params.ok, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.2
theorem Params.ok_nDelta {p : Params} (hp : p.ok = true) : p.nΔ ≤ p.fieldBits := by
  simp only [Params.ok, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.2

/-! ## Counting lemmas -/

/-- A duplicate-free list with no three members satisfying `P` has at most two that do. -/
theorem filter_length_le_two {α : Type} (l : List α) (hnd : l.Nodup) (P : α → Bool)
    (h3 : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, x ≠ y → x ≠ z → y ≠ z → P x = true → P y = true → P z = true → False) :
    (l.filter P).length ≤ 2 := by
  generalize hl : l.filter P = m
  have hnd' : m.Nodup := hl ▸ hnd.filter _
  have hmem : ∀ x ∈ m, x ∈ l ∧ P x = true := by intro x hx; rw [← hl] at hx; exact List.mem_filter.mp hx
  match m, hnd', hmem with
  | [], _, _ => simp
  | [_], _, _ => simp
  | [_, _], _, _ => simp
  | x :: y :: z :: _, hnd', hmem =>
    exfalso
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
    have hx := hmem x (by simp); have hy := hmem y (by simp); have hz := hmem z (by simp)
    exact h3 x hx.1 y hy.1 z hz.1 hnd'.1.1 hnd'.1.2.1 hnd'.2.1.1 hx.2 hy.2 hz.2

/-- A duplicate-free list with no two members satisfying `P` has at most one that does. -/
theorem filter_length_le_one {α : Type} (l : List α) (hnd : l.Nodup) (P : α → Bool)
    (h2 : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → P x = true → P y = true → False) :
    (l.filter P).length ≤ 1 := by
  generalize hl : l.filter P = m
  have hnd' : m.Nodup := hl ▸ hnd.filter _
  have hmem : ∀ x ∈ m, x ∈ l ∧ P x = true := by intro x hx; rw [← hl] at hx; exact List.mem_filter.mp hx
  match m, hnd', hmem with
  | [], _, _ => simp
  | [_], _, _ => simp
  | x :: y :: _, hnd', hmem =>
    exfalso
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
    have hx := hmem x (by simp); have hy := hmem y (by simp)
    exact h2 x hx.1 y hy.1 hnd'.1.1 hx.2 hy.2

/-- Union bound: the members satisfying some `P t`, `t ∈ T`, are at most the sum over `T`. -/
theorem filter_any_le {α β : Type} (l : List α) (P : β → α → Bool) :
    ∀ T : List β, (l.filter fun a => T.any fun t => P t a).length ≤ (T.map fun t => (l.filter (P t)).length).sum := by
  intro T
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    have key : ∀ (l : List α), (l.filter fun a => P t a || T.any fun t => P t a).length ≤
        (l.filter (P t)).length + (l.filter fun a => T.any fun t => P t a).length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ihl =>
        simp only [List.filter_cons]
        cases h1 : P t a <;> cases h2 : T.any (fun t => P t a) <;> simp <;> omega
    exact Nat.le_trans (key l) (Nat.add_le_add_left ih _)

/-! ## The third challenge: `Δ` with grinding -/

section Delta

variable {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 2]

/-- A challenge `c < 2^(nΔ + w)` passes the grinding iff its top `w` bits are zero, that is
`c < 2^nΔ`; then its `nΔ` bits are `Δ` (Rust `decode_delta`, `grinding_ok`). -/
def grindOk (p : Params) (c : Nat) : Bool := decide (c < 2 ^ p.nΔ)

/-- If no three distinct keys are accepted, and `emb` (the `nΔ` bits of `Δ` into `F`) is
injective, then at most `2^(nΔ + w) / 2^B` of the third challenges pass grinding and are
accepted. -/
theorem delta_round (p : Params) (hp : p.ok = true) (emb : Nat → F)
    (hemb : ∀ a b, a < 2 ^ p.nΔ → b < 2 ^ p.nΔ → emb a = emb b → a = b) (acc : F → Bool)
    (h3 : ∀ x y z : F, x ≠ y → x ≠ z → y ≠ z → acc x = true → acc y = true → acc z = true → False) :
    ((List.range (2 ^ (p.nΔ + p.w))).filter fun c => grindOk p c && acc (emb c)).length * 2 ^ p.B ≤
      2 ^ (p.nΔ + p.w) := by
  have hle : ((List.range (2 ^ (p.nΔ + p.w))).filter fun c => grindOk p c && acc (emb c)).length ≤ 2 := by
    apply filter_length_le_two _ List.nodup_range
    intro x _ y _ z _ hxy hxz hyz px py pz
    simp only [grindOk, Bool.and_eq_true, decide_eq_true_eq] at px py pz
    exact h3 (emb x) (emb y) (emb z) (fun e => hxy (hemb x y px.1 py.1 e)) (fun e => hxz (hemb x z px.1 pz.1 e))
      (fun e => hyz (hemb y z py.1 pz.1 e)) px.2 py.2 pz.2
  have hpow : 2 * 2 ^ p.B ≤ 2 ^ (p.nΔ + p.w) := by
    rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (p.ok_delta hp)
  exact Nat.le_trans (Nat.mul_le_mul_right _ hle) hpow

open Classical in
/-- **The third round for SHA-256.** If the block the commitment holds does not compress to the
claimed digest, and the batched defect is nonzero, then at most `2^(nΔ + w) / 2^B` of the third
challenges pass the grinding and are accepted. -/
theorem delta_round_sha256 (p : Params) (hp : p.ok = true) (emb : Nat → F)
    (hemb : ∀ a b, a < 2 ^ p.nΔ → b < 2 ^ p.nΔ → emb a = emb b → a = b)
    (hin digest : Vector UInt32 8) (claims : List (Lin × Bool))
    (hclaims : ∀ (i : Nat) (_ : i < 8) (j : Nat) (hj : j < 32),
      ((shaRun.val.getD i zeroW)[j], digest[i].toBitVec.getLsbD j) ∈ claims)
    (q0 : F → Nat → F) (v0 : Nat → F) (w0 : Nat → Bool) (qstar : F → F) (vstar ustar : F)
    (hfix : ∀ Δ (i : Nat) (_ : i < 8) (j : Nat) (_ : j < 32), q0 Δ (32 * i + j) = bit (hin[i].toBitVec.getLsbD j) * Δ)
    (hcorr : ∀ Δ j, j ∉ derivedOuts shaCircuit.rows → Corr (q0 Δ) v0 w0 Δ j)
    (hstar : ∀ Δ, qstar Δ = vstar + ustar * Δ) (χ : Nat → F) (at' bt : F)
    (hd : bsum χ (fun k => bit (k.defect (bits shaCircuit.rows w0))) 0 (constraints shaCircuit claims) ≠ 0)
    (hbad : digest ≠ sha256Compress hin (blockOf (bits shaCircuit.rows w0))) :
    ((List.range (2 ^ (p.nΔ + p.w))).filter fun c => grindOk p c &&
        decide (Accepts (keys (emb c) shaCircuit.rows (q0 (emb c))) (qstar (emb c)) (emb c) χ
          (constraints shaCircuit claims) at' bt)).length * 2 ^ p.B ≤ 2 ^ (p.nΔ + p.w) := by
  apply delta_round p hp emb hemb
    (fun Δ => decide (Accepts (keys Δ shaCircuit.rows (q0 Δ)) (qstar Δ) Δ χ (constraints shaCircuit claims) at' bt))
  intro x y z hxy hxz hyz ax ay az
  apply hbad
  simp only [decide_eq_true_eq] at ax ay az
  exact voleqs_sha256 shaCircuit_ordered hin digest claims hclaims q0 v0 w0 qstar vstar ustar hfix hcorr hstar χ at' bt x y z
    hxy hxz hyz (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro Δ (rfl | rfl | rfl) <;> assumption)
    (Or.inr hd)

end Delta

/-! ## The second challenge: the batching vector -/

section Chi

variable {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 2] [DecidableEq F]

/-- For a failing constraint `j` and any values of the other coordinates of `χ`, at most
`|F| / 2^B` values of `χ j` cancel the batched defect (`univ` lists the `2^fieldBits` elements
of `F` once each). -/
theorem chi_round (p : Params) (hp : p.ok = true) (univ : List F) (hnd : univ.Nodup) (_hall : ∀ x : F, x ∈ univ)
    (hcard : univ.length = 2 ^ p.fieldBits) (w : Nat → Bool) (ks : List Cons) (j : Nat) (hj : j < ks.length)
    (hfail : ks[j].defect w = true) (χ : Nat → F) :
    (univ.filter fun x => decide (bsum (upd χ j x) (fun k => bit (k.defect w)) 0 ks = 0)).length * 2 ^ p.B ≤
      univ.length := by
  have hle : (univ.filter fun x => decide (bsum (upd χ j x) (fun k => bit (k.defect w)) 0 ks = 0)).length ≤ 1 := by
    apply filter_length_le_one _ hnd
    intro x _ y _ hxy px py
    simp only [decide_eq_true_eq] at px py
    exact batch_change_one w ks j hj hfail (upd χ j x) (upd χ j y)
      (fun i hi => by simp [upd, hi]) (by simp [upd]; exact hxy) ⟨px, py⟩
  rw [hcard]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hle) (by rw [Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) (p.ok_chi hp))

/-- **The second round for SHA-256.** If the block the commitment holds does not compress to
the claimed digest, some constraint `j` fails, fixed before `χ`; for every value of the other
coordinates of `χ`, at most `|F| / 2^B` values of `χ j` cancel the batched defect. -/
theorem chi_round_sha256 (p : Params) (hp : p.ok = true) (univ : List F) (hnd : univ.Nodup) (hall : ∀ x : F, x ∈ univ)
    (hcard : univ.length = 2 ^ p.fieldBits)
    (hin digest : Vector UInt32 8) (claims : List (Lin × Bool))
    (hclaims : ∀ (i : Nat) (_ : i < 8) (j : Nat) (hj : j < 32),
      ((shaRun.val.getD i zeroW)[j], digest[i].toBitVec.getLsbD j) ∈ claims)
    (q0 : F → Nat → F) (v0 : Nat → F) (w0 : Nat → Bool)
    (hfix : ∀ Δ (i : Nat) (_ : i < 8) (j : Nat) (_ : j < 32), q0 Δ (32 * i + j) = bit (hin[i].toBitVec.getLsbD j) * Δ)
    (hcorr : ∀ Δ j, j ∉ derivedOuts shaCircuit.rows → Corr (q0 Δ) v0 w0 Δ j)
    (hbad : digest ≠ sha256Compress hin (blockOf (bits shaCircuit.rows w0))) :
    ∃ j, ∀ χ : Nat → F,
      (univ.filter fun x => decide (bsum (upd χ j x) (fun k => bit (k.defect (bits shaCircuit.rows w0))) 0
        (constraints shaCircuit claims) = 0)).length * 2 ^ p.B ≤ univ.length := by
  have hfail : ∃ k ∈ constraints shaCircuit claims, k.defect (bits shaCircuit.rows w0) = true := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ k ∈ constraints shaCircuit claims, k.defect (bits shaCircuit.rows w0) = false := by
      intro k hk
      cases h : k.defect (bits shaCircuit.rows w0)
      · rfl
      · exact absurd ⟨k, hk, h⟩ hno
    obtain ⟨hsat, hcl⟩ := sat_of_defects shaCircuit shaCircuit_ordered claims w0 hall
    exact hbad (sha256_of_sat hin digest claims hclaims _ hsat hcl
      (fixed_bits shaCircuit_ordered hin q0 v0 w0 hfix hcorr 0 1 (by grind)))
  obtain ⟨k, hk, hkf⟩ := hfail
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
  exact ⟨j, fun χ => chi_round p hp univ hnd hall hcard _ _ j hj hkf χ⟩

end Chi

/-! ## The first challenge: the consistency hash (FAEST v3 Lemma 10.26) -/

section KOS

variable {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 2]

/-- Vectors are functions from coordinates to `F`, with pointwise operations. -/
def vadd (x y : Nat → F) : Nat → F := fun i => x i + y i
def smul (a : F) (x : Nat → F) : Nat → F := fun i => a * x i

/-- For openings `a, b, c` (a key `Δ` and the verifier's vector `q` at it), the vector that is
zero iff the three points are collinear in `F × F^ℓ` (for distinct `Δ`):
`(Δ_b - Δ_a)(q_c - q_a) - (Δ_c - Δ_a)(q_b - q_a)`, signs dropped in characteristic 2. -/
def tri (a b c : F × (Nat → F)) : Nat → F :=
  vadd (smul (b.1 + a.1) (vadd c.2 a.2)) (smul (c.1 + a.1) (vadd b.2 a.2))

/-- A hash key is bad for `S` when it maps some non-collinear triple of openings with distinct
keys to zero. -/
def Bad (H : (Nat → F) → Nat → F) (S : List (F × (Nat → F))) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 ∧ tri a b c ≠ (fun _ => 0) ∧ H (tri a b c) = fun _ => 0

/-- An opening passes the consistency check `H q = D + Δ ũ`. -/
def Passes (H : (Nat → F) → Nat → F) (D ut : Nat → F) (a : F × (Nat → F)) : Prop :=
  H a.2 = vadd D (smul a.1 ut)

/-- **Line extraction.** For a linear hash that is not bad for `S` (a graph: distinct keys),
the openings that pass the consistency check, whatever `D` and `ũ` the prover sends, all lie on
one line: `q = v + Δ u`. -/
theorem kos_line (H : (Nat → F) → Nat → F) (hadd : ∀ x y, H (vadd x y) = vadd (H x) (H y))
    (hsmul : ∀ a x, H (smul a x) = smul a (H x)) (S : List (F × (Nat → F)))
    (hgraph : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a = b) (hgood : ¬ Bad H S) (D ut : Nat → F) :
    ∃ u v : Nat → F, ∀ a ∈ S, Passes H D ut a → a.2 = vadd v (smul a.1 u) := by
  -- The image of a triple of passing openings is zero.
  have himg : ∀ a b c : F × (Nat → F), Passes H D ut a → Passes H D ut b → Passes H D ut c →
      H (tri a b c) = fun _ => 0 := by
    intro a b c ha hb hc
    unfold Passes at ha hb hc
    simp only [tri, hadd, hsmul, ha, hb, hc]
    funext i
    simp only [vadd, smul]
    grind
  by_cases hex : ∃ a ∈ S, ∃ b ∈ S, a.1 ≠ b.1 ∧ Passes H D ut a ∧ Passes H D ut b
  · obtain ⟨a, ha, b, hb, hab, pa, pb⟩ := hex
    have hne : b.1 + a.1 ≠ 0 := by intro e; apply hab; grind
    let u : Nat → F := fun i => (b.2 i + a.2 i) / (b.1 + a.1)
    refine ⟨u, fun i => a.2 i + a.1 * u i, fun c hc pc => ?_⟩
    by_cases hca : c.1 = a.1
    · rw [hgraph c hc a ha hca]
      funext i; simp only [vadd, smul]; grind
    by_cases hcb : c.1 = b.1
    · rw [hgraph c hc b hb hcb]
      funext i; simp only [vadd, smul, u]; grind
    have hz : tri a b c = fun _ => 0 := by
      apply Classical.byContradiction
      intro hz
      exact hgood ⟨a, ha, b, hb, c, hc, hab, Ne.symm hca, Ne.symm hcb, hz, himg a b c pa pb pc⟩
    funext i
    have hi := congrFun hz i
    simp only [tri, vadd, smul, u] at hi ⊢
    grind
  · -- At most one key passes: every passing opening is that one, or there is none.
    by_cases hone : ∃ a ∈ S, Passes H D ut a
    · obtain ⟨a, ha, pa⟩ := hone
      refine ⟨fun _ => 0, a.2, fun c hc pc => ?_⟩
      have hca : c.1 = a.1 := by
        apply Classical.byContradiction; intro hne; exact hex ⟨c, hc, a, ha, hne, pc, pa⟩
      rw [hgraph c hc a ha hca]
      funext i; simp only [vadd, smul]; grind
    · exact ⟨fun _ => 0, fun _ => 0, fun c hc pc => absurd ⟨c, hc, pc⟩ hone⟩

/-- Monotonicity of a filter's length in its predicate. -/
theorem filter_length_mono {α : Type} (l : List α) (P Q : α → Bool) (h : ∀ a ∈ l, P a = true → Q a = true) :
    (l.filter P).length ≤ (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.filter_cons]
    cases hp : P a <;> cases hq : Q a <;> simp
    · omega
    · exact Nat.le_succ_of_le ih'
    · exact absurd (h a (by simp) hp) (by simp [hq])
    · exact ih'

/-- A sum of terms each at most `m / c` is at most `length · m / c`. -/
theorem sum_mul_le {β : Type} (f : β → Nat) (c m : Nat) :
    ∀ T : List β, (∀ t ∈ T, f t * c ≤ m) → (T.map f).sum * c ≤ T.length * m := by
  intro T
  induction T with
  | nil => intro _; simp
  | cons t T ih =>
    intro h
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.succ_mul]
    have := ih (fun x hx => h x (List.mem_cons_of_mem t hx))
    have := h t (by simp)
    omega

open Classical in
/-- **The consistency round.** For a graph `S` of at most `2^nΔ` openings fixed before the hash
key, and a `2^-(fieldBits · r)`-universal family of linear hashes indexed by `keys`, at most
`|keys| / 2^B` keys are bad. -/
theorem kos_round {K : Type} (p : Params) (hp : p.ok = true) (keys : List K) (H : K → (Nat → F) → Nat → F)
    (L : Nat)
    (huniv : ∀ x : Nat → F, (∀ i, L ≤ i → x i = 0) → x ≠ (fun _ => 0) →
      (keys.filter fun α => decide (H α x = fun _ => 0)).length * 2 ^ (p.fieldBits * p.r) ≤ keys.length)
    (S : List (F × (Nat → F))) (hS : S.length ≤ 2 ^ p.nΔ) (hsupp : ∀ a ∈ S, ∀ i, L ≤ i → a.2 i = 0) :
    (keys.filter fun α => decide (Bad (H α) S)).length * 2 ^ p.B ≤ keys.length := by
  let T : List ((F × (Nat → F)) × (F × (Nat → F)) × (F × (Nat → F))) :=
    S.flatMap fun a => S.flatMap fun b => S.map fun c => (a, b, c)
  let P : ((F × (Nat → F)) × (F × (Nat → F)) × (F × (Nat → F))) → K → Bool := fun t α =>
    decide (tri t.1 t.2.1 t.2.2 ≠ (fun _ => 0) ∧ H α (tri t.1 t.2.1 t.2.2) = fun _ => 0)
  have hmemT : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, (a, b, c) ∈ T := by
    intro a ha b hb c hc
    simp only [T, List.mem_flatMap, List.mem_map]
    exact ⟨a, ha, b, hb, c, hc, rfl⟩
  have hlenT : T.length ≤ (2 ^ p.nΔ) * ((2 ^ p.nΔ) * (2 ^ p.nΔ)) := by
    have : ∀ (X : List (F × (Nat → F))), (X.flatMap fun a => S.flatMap fun b => S.map fun c => (a, b, c)).length =
        X.length * (S.length * S.length) := by
      have inner : ∀ (a : F × (Nat → F)) (Y : List (F × (Nat → F))),
          (Y.flatMap fun b => S.map fun c => (a, b, c)).length = Y.length * S.length := by
        intro a Y
        induction Y with
        | nil => simp
        | cons y Y ih => simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]; grind
      intro X
      induction X with
      | nil => simp
      | cons x X ih => simp only [List.flatMap_cons, List.length_append, inner, ih, List.length_cons]; grind
    rw [this S]
    exact Nat.mul_le_mul hS (Nat.mul_le_mul hS hS)
  -- Bad keys make some ordered triple's predicate hold.
  have h1 : (keys.filter fun α => decide (Bad (H α) S)).length ≤ (keys.filter fun α => T.any fun t => P t α).length := by
    apply filter_length_mono
    intro α _ hb
    simp only [decide_eq_true_eq] at hb
    obtain ⟨a, ha, b, hb', c, hc, _, _, _, hz, hH⟩ := hb
    simp only [List.any_eq_true]
    exact ⟨(a, b, c), hmemT a ha b hb' c hc, by simp [P, hz, hH]⟩
  -- Each triple's predicate holds for at most `|keys| / 2^(fieldBits r)` keys.
  have h2 : ∀ t ∈ T, (keys.filter (P t)).length * 2 ^ (p.fieldBits * p.r) ≤ keys.length := by
    intro t ht
    by_cases hz : tri t.1 t.2.1 t.2.2 = fun _ => 0
    · have : keys.filter (P t) = [] := by
        simp only [List.filter_eq_nil_iff, P, hz]; intro _ _; simp
      simp [this]
    · have hts : ∀ i, L ≤ i → tri t.1 t.2.1 t.2.2 i = 0 := by
        intro i hi
        obtain ⟨a, ha, b, hb, c, hc, rfl⟩ : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, t = (a, b, c) := by
          simp only [T, List.mem_flatMap, List.mem_map] at ht
          obtain ⟨a, ha, b, hb, c, hc, e⟩ := ht
          exact ⟨a, ha, b, hb, c, hc, e.symm⟩
        simp only [tri, vadd, smul, hsupp a ha i hi, hsupp b hb i hi, hsupp c hc i hi]
        grind
      exact Nat.le_trans (Nat.mul_le_mul_right _ (filter_length_mono keys _ _ (fun α _ h => by
        simp only [P, decide_eq_true_eq] at h; simp [h.2]))) (huniv _ hts hz)
  have hsum := sum_mul_le (fun t => (keys.filter (P t)).length) (2 ^ (p.fieldBits * p.r)) keys.length T h2
  have hbad : (keys.filter fun α => decide (Bad (H α) S)).length * 2 ^ (p.fieldBits * p.r) ≤
      2 ^ (3 * p.nΔ) * keys.length := by
    have h3 : (2 : Nat) ^ (3 * p.nΔ) = 2 ^ p.nΔ * (2 ^ p.nΔ * 2 ^ p.nΔ) := by
      rw [show 3 * p.nΔ = p.nΔ + (p.nΔ + p.nΔ) by omega, Nat.pow_add, Nat.pow_add]
    rw [h3]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans h1 (filter_any_le keys P T)))
      (Nat.le_trans hsum (Nat.mul_le_mul_right _ hlenT))
  -- `2^(3 nΔ + B) ≤ 2^(fieldBits r)`, so dividing by `2^(3 nΔ)` gives the claim.
  have hpow : 2 ^ (3 * p.nΔ) * 2 ^ p.B ≤ 2 ^ (p.fieldBits * p.r) := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (p.ok_kos hp)
  have hpos : 0 < 2 ^ (3 * p.nΔ) := Nat.two_pow_pos _
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc 2 ^ (3 * p.nΔ) * ((keys.filter fun α => decide (Bad (H α) S)).length * 2 ^ p.B)
      = (keys.filter fun α => decide (Bad (H α) S)).length * (2 ^ (3 * p.nΔ) * 2 ^ p.B) := by
        rw [Nat.mul_comm, Nat.mul_assoc, Nat.mul_comm (2 ^ p.B)]
    _ ≤ (keys.filter fun α => decide (Bad (H α) S)).length * 2 ^ (p.fieldBits * p.r) := Nat.mul_le_mul_left _ hpow
    _ ≤ 2 ^ (3 * p.nΔ) * keys.length := hbad

end KOS

/-! ## Concrete instantiation on `BinExt320` and `voleHashExt` (all field/hash hypotheses discharged) -/

section ConcreteBinExt320

/-- **Third round on `BinExt320`** with `hemb` discharged by `embBinExt320_inj_lt`. -/
theorem delta_round_binExt320 (p : Params) (hp : p.ok = true) (hfb : p.fieldBits = 320)
    (acc : BinExt320 → Bool)
    (h3 : ∀ x y z : BinExt320, x ≠ y → x ≠ z → y ≠ z →
      acc x = true → acc y = true → acc z = true → False) :
    ((List.range (2 ^ (p.nΔ + p.w))).filter fun c => grindOk p c && acc (embBinExt320 c)).length *
        2 ^ p.B ≤ 2 ^ (p.nΔ + p.w) :=
  delta_round p hp embBinExt320 (embBinExt320_inj_lt p.nΔ (hfb ▸ p.ok_nDelta hp)) acc h3

open Classical in
/-- **Third round for SHA-256 on `BinExt320`** (zero field/embedding hypotheses). -/
theorem delta_round_sha256_binExt320 (p : Params) (hp : p.ok = true) (hfb : p.fieldBits = 320)
    (hin digest : Vector UInt32 8) (claims : List (Lin × Bool))
    (hclaims : ∀ (i : Nat) (_ : i < 8) (j : Nat) (hj : j < 32),
      ((shaRun.val.getD i zeroW)[j], digest[i].toBitVec.getLsbD j) ∈ claims)
    (q0 : BinExt320 → Nat → BinExt320) (v0 : Nat → BinExt320) (w0 : Nat → Bool)
    (qstar : BinExt320 → BinExt320) (vstar ustar : BinExt320)
    (hfix : ∀ Δ (i : Nat) (_ : i < 8) (j : Nat) (_ : j < 32),
      q0 Δ (32 * i + j) = bit (hin[i].toBitVec.getLsbD j) * Δ)
    (hcorr : ∀ Δ j, j ∉ derivedOuts shaCircuit.rows → Corr (q0 Δ) v0 w0 Δ j)
    (hstar : ∀ Δ, qstar Δ = vstar + ustar * Δ) (χ : Nat → BinExt320) (at' bt : BinExt320)
    (hd : bsum χ (fun k => bit (k.defect (bits shaCircuit.rows w0))) 0 (constraints shaCircuit claims) ≠ 0)
    (hbad : digest ≠ sha256Compress hin (blockOf (bits shaCircuit.rows w0))) :
    ((List.range (2 ^ (p.nΔ + p.w))).filter fun c => grindOk p c &&
        decide (Accepts (keys (embBinExt320 c) shaCircuit.rows (q0 (embBinExt320 c)))
          (qstar (embBinExt320 c)) (embBinExt320 c) χ (constraints shaCircuit claims) at' bt)).length *
        2 ^ p.B ≤ 2 ^ (p.nΔ + p.w) :=
  delta_round_sha256 p hp embBinExt320 (embBinExt320_inj_lt p.nΔ (hfb ▸ p.ok_nDelta hp))
    hin digest claims hclaims q0 v0 w0 qstar vstar ustar hfix hcorr hstar χ at' bt hd hbad

/-- **Second round on `BinExt320`** with `BinExt320.elems` discharging all universe hypotheses. -/
theorem chi_round_binExt320 (p : Params) (hp : p.ok = true) (hfb : p.fieldBits = 320)
    (w : Nat → Bool) (ks : List Cons) (j : Nat) (hj : j < ks.length)
    (hfail : ks[j].defect w = true) (χ : Nat → BinExt320) :
    (BinExt320.elems.filter fun x => decide (bsum (upd χ j x) (fun k => bit (k.defect w)) 0 ks = 0)).length *
        2 ^ p.B ≤ BinExt320.elems.length :=
  chi_round p hp BinExt320.elems BinExt320.nodup_elems BinExt320.mem_elems
    (hfb ▸ BinExt320.length_elems) w ks j hj hfail χ

/-- **Second round for SHA-256 on `BinExt320`** (zero field/universe hypotheses). -/
theorem chi_round_sha256_binExt320 (p : Params) (hp : p.ok = true) (hfb : p.fieldBits = 320)
    (hin digest : Vector UInt32 8) (claims : List (Lin × Bool))
    (hclaims : ∀ (i : Nat) (_ : i < 8) (j : Nat) (hj : j < 32),
      ((shaRun.val.getD i zeroW)[j], digest[i].toBitVec.getLsbD j) ∈ claims)
    (q0 : BinExt320 → Nat → BinExt320) (v0 : Nat → BinExt320) (w0 : Nat → Bool)
    (hfix : ∀ Δ (i : Nat) (_ : i < 8) (j : Nat) (_ : j < 32),
      q0 Δ (32 * i + j) = bit (hin[i].toBitVec.getLsbD j) * Δ)
    (hcorr : ∀ Δ j, j ∉ derivedOuts shaCircuit.rows → Corr (q0 Δ) v0 w0 Δ j)
    (hbad : digest ≠ sha256Compress hin (blockOf (bits shaCircuit.rows w0))) :
    ∃ j, ∀ χ : Nat → BinExt320,
      (BinExt320.elems.filter fun x => decide (bsum (upd χ j x)
        (fun k => bit (k.defect (bits shaCircuit.rows w0))) 0
        (constraints shaCircuit claims) = 0)).length * 2 ^ p.B ≤ BinExt320.elems.length :=
  chi_round_sha256 p hp BinExt320.elems BinExt320.nodup_elems BinExt320.mem_elems
    (hfb ▸ BinExt320.length_elems) hin digest claims hclaims q0 v0 w0 hfix hcorr hbad

/-- **Line extraction for `voleHashExt`** (`hadd` and `hsmul` discharged). -/
theorem kos_line_voleHash (blocks r : Nat) (α : List (List BinExt320))
    (S : List (BinExt320 × (Nat → BinExt320)))
    (hgraph : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a = b)
    (hgood : ¬ Bad (voleHashExt blocks r α) S) (D ut : Nat → BinExt320) :
    ∃ u v : Nat → BinExt320, ∀ a ∈ S, Passes (voleHashExt blocks r α) D ut a →
      a.2 = vadd v (smul a.1 u) :=
  kos_line (voleHashExt blocks r α)
    (voleHashExt_add blocks r α) (voleHashExt_smul blocks r α) S hgraph hgood D ut

open Classical in
/-- **First round (consistency hash) for `voleHashExt` over `BinExt320`** (`huniv` discharged):
for any parameter set `p` with `p.ok = true` and `p.fieldBits = 320` (e.g. `qromS`, `B = 265`),
any `blocks` and `L = 320 * (blocks + p.r)`, and any graph `S` of at most `2^p.nΔ` openings
supported below `L`, at most `|keys| / 2^p.B` hash keys in `voleHashKeys blocks p.r` are bad. -/
theorem kos_round_voleHash (p : Params) (hp : p.ok = true) (hfb : p.fieldBits = 320)
    (blocks : Nat) (S : List (BinExt320 × (Nat → BinExt320)))
    (hS : S.length ≤ 2 ^ p.nΔ)
    (hsupp : ∀ a ∈ S, ∀ i, 320 * (blocks + p.r) ≤ i → a.2 i = 0) :
    ((voleHashKeys blocks p.r).filter fun α => decide (Bad (voleHashExt blocks p.r α) S)).length *
        2 ^ p.B ≤ (voleHashKeys blocks p.r).length :=
  kos_round p hp (voleHashKeys blocks p.r) (voleHashExt blocks p.r) (320 * (blocks + p.r))
    (fun x hx hne => hfb ▸ voleHashExt_univ blocks p.r x hx hne) S hS hsupp

open Classical in
/-- Deployed `qromS` (`B = 265`, `nΔ = 250`, `w = 16`, `r = 4`, `BinExt320`) consistency round
with zero field/hash hypotheses. -/
theorem kos_round_voleHash_qromS (blocks : Nat) (S : List (BinExt320 × (Nat → BinExt320)))
    (hS : S.length ≤ 2 ^ qromS.nΔ)
    (hsupp : ∀ a ∈ S, ∀ i, 320 * (blocks + qromS.r) ≤ i → a.2 i = 0) :
    ((voleHashKeys blocks qromS.r).filter fun α =>
        decide (Bad (voleHashExt blocks qromS.r α) S)).length * 2 ^ qromS.B ≤
      (voleHashKeys blocks qromS.r).length :=
  kos_round_voleHash qromS qromS_ok rfl blocks S hS hsupp

end ConcreteBinExt320

end PanZk.Zkvm.VoleQsRbr
