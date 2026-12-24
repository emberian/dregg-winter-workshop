-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.ReadsSpec

/-!
# `SolanaLift.LastProof.WiresSpec` — the wires' check of `mainG`

The section of `mainG` from `-- The wires:` to `same sum claim` (`wiresPart`): the coin `ν` (`nuC`, drawn from the digest as it is), the
claim `Σ_t ν^t w_t` from the reads' four values, `k` rounds of `nch + 1` elements (`fRoundW p`), the `4 nch` values `e t c` (`eWires`),
their products by slot, and the check `eq(r, r') Σ_t ν^t Π_c e[t][c] = claim`, `r` the rows' point. It makes the steps `wiresL`
(`wiresPart_makes`); over the values (`wires_vals`) every step finds known what it reads, and what the check found is `AcceptsH`'s field
`wires`, of the round polynomials the proof sends (`sentWires`) and the rounds' challenges (`coinsR2`):

  `scRun (sentWires p I dig w) (fun _ => nch + 1) [] (combine ν w) (coinsR2 p I dig) =
    some (mul (mle (eqTab r) (coinsR2 p I dig)) (combine ν (prodTo (eWires p I t) nch)))`.

**Where things are afterwards** (the section's rooms from `N`, `wiresRooms p = k + 9` of them): `ν` at `N`, the rounds' challenges from
`N + 24`, the four products from `N + 24 (k + 1)`, the claim at `C` (`claimWires`); the wires' part of the proof (`(nch + 1) k + 4 nch`
elements from `wiresAddr p`) is known where the proof has it; the transcript is `digWires p I dig`, the pool as before.
-/

namespace SolanaLift.LastProof
open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## The products by slot -/

/-- The steps of the product of slot `t`: `e[t][0] e[t][1]`, then times each `e[t][c]` after. -/
def prodOneL (P e nch t : Nat) : List Step :=
  .op .mul (P + 24 * t) (e + 24 * (nch * t)) (e + 24 * (nch * t + 1)) ::
    (List.range (nch - 2)).flatMap fun j => [.op .mul (P + 24 * t) (P + 24 * t) (e + 24 * (nch * t + (2 + j)))]

def prodsL (P e nch : Nat) : List Step := (List.range 4).flatMap (prodOneL P e nch)

theorem prodTail_val {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (D : Nat) (ad : Nat → Nat) (f : Nat → Ext)
    (hD : Room D 24) (hs : ∀ i, SepN (ad i) D) :
    ∀ (q : Nat) (σ σ' : VSt), runS sv ((List.range q).flatMap fun j => [Step.op .mul D D (ad (2 + j))]) σ = σ' →
      σ.elts D = some (Dsig.LastProof.prodTo f 2) → (∀ i, i < q + 2 → σ.elts (ad i) = some (f i)) →
      σ'.elts D = some (Dsig.LastProof.prodTo f (q + 2)) ∧ (∀ x, SepN x D → σ'.elts x = σ.elts x) ∧
      (σ.ok → σ'.ok) ∧ σ'.facts = σ.facts ∧ σ'.dig = σ.dig ∧ σ'.pool = σ.pool
  | 0, σ, σ', hσ, h2, _ => by
    simp only [List.range_zero, List.flatMap_nil, runS_nil] at hσ
    subst hσ
    exact ⟨h2, fun _ _ => rfl, id, rfl, rfl, rfl⟩
  | q + 1, σ, σ', hσ, h2, hf => by
    obtain ⟨e0, x0, o0, f0, d0, p0⟩ := prodTail_val hsv D ad f hD hs q σ _ rfl h2 (fun i hi => hf i (by omega))
    rw [List.range_succ, List.flatMap_append, runS_append] at hσ
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hσ
    generalize runS sv ((List.range q).flatMap fun j => [Step.op .mul D D (ad (2 + j))]) σ = σ0 at hσ e0 x0 o0 f0 d0 p0
    rw [runS_flat hsv _ _ σ0 rfl, runS_nil] at hσ
    obtain ⟨e1, x1, o1, f1, d1, p1⟩ := op_put E I .mul D D (ad (2 + q)) σ0
    rw [hσ] at e1 x1 o1 f1 d1 p1
    have a0 : σ0.elts (ad (2 + q)) = some (f (q + 2)) := by
      rw [x0 _ (hs _), Nat.add_comm 2 q]
      exact hf _ (by omega)
    simp only [FOp.val, VSt.val_of _ e0, VSt.val_of _ a0] at e1
    refine ⟨by rw [e1]; rfl, fun x hx => by rw [x1 x hx, x0 x hx], fun h => o1.mpr ⟨o0 h, hD, VSt.has_of _ e0, VSt.has_of _ a0,
      (by intro e; cases e), Or.inl rfl, Or.inr (hs _)⟩, by rw [f1, f0], by rw [d1, d0], by rw [p1, p0]⟩

theorem prodOne_val {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (D : Nat) (ad : Nat → Nat) (f : Nat → Ext)
    (n : Nat) (hn : 2 ≤ n) (hD : Room D 24) (hs : ∀ i, SepN (ad i) D) (σ σ' : VSt)
    (hσ : runS sv (.op .mul D (ad 0) (ad 1) :: (List.range (n - 2)).flatMap fun j => [Step.op .mul D D (ad (2 + j))]) σ = σ')
    (hf : ∀ i, i < n → σ.elts (ad i) = some (f i)) :
    σ'.elts D = some (Dsig.LastProof.prodTo f n) ∧ (∀ x, SepN x D → σ'.elts x = σ.elts x) ∧
      (σ.ok → σ'.ok) ∧ σ'.facts = σ.facts ∧ σ'.dig = σ.dig ∧ σ'.pool = σ.pool := by
  rw [runS_flat hsv _ _ σ rfl] at hσ
  obtain ⟨e1, x1, o1, f1, d1, p1⟩ := op_put E I .mul D (ad 0) (ad 1) σ
  generalize Step.val1 E I (.op .mul D (ad 0) (ad 1)) σ = σ1 at hσ e1 x1 o1 f1 d1 p1
  have a0 := hf 0 (by omega)
  have a1 := hf 1 (by omega)
  simp only [FOp.val, VSt.val_of _ a0, VSt.val_of _ a1] at e1
  have e1' : σ1.elts D = some (Dsig.LastProof.prodTo f 2) := by
    rw [e1]
    show _ = some (CommRingOps.mul (CommRingOps.mul CommRingOps.one (f 0)) (f 1))
    rw [one_mul]
  obtain ⟨eR, xR, oR, fR, dR, pR⟩ := prodTail_val hsv D ad f hD hs (n - 2) σ1 σ' hσ e1'
    (fun i hi => by rw [x1 _ (hs i)]; exact hf i (by omega))
  rw [show n - 2 + 2 = n by omega] at eR
  exact ⟨eR, fun x hx => by rw [xR x hx, x1 x hx], fun h => oR (o1.mpr ⟨h, hD, VSt.has_of _ a0, VSt.has_of _ a1,
    (by intro e; cases e), Or.inr (hs 0), Or.inr (hs 1)⟩), by rw [fR, f1], by rw [dR, d1], by rw [pR, p1]⟩

/-- **The products by slot over the values**: `Π_c e[t][c]` at `P + 24 t`, for each slot `t` done. -/
theorem prods_val {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (P e n : Nat) (ev : Nat → Nat → Ext)
    (hn : 2 ≤ n) (hP : Room P 96) (he : P + 96 ≤ e) :
    ∀ (T : Nat) (σ σ' : VSt), runS sv ((List.range T).flatMap (prodOneL P e n)) σ = σ' → T ≤ 4 →
      (∀ t c, t < 4 → c < n → σ.elts (e + 24 * (n * t + c)) = some (ev t c)) →
      (∀ t, t < T → σ'.elts (P + 24 * t) = some (Dsig.LastProof.prodTo (ev t) n)) ∧
      (∀ x, x + 24 ≤ P ∨ P + 96 ≤ x → σ'.elts x = σ.elts x) ∧
      (σ.ok → σ'.ok) ∧ σ'.facts = σ.facts ∧ σ'.dig = σ.dig ∧ σ'.pool = σ.pool
  | 0, σ, σ', hσ, _, _ => by
    simp only [List.range_zero, List.flatMap_nil, runS_nil] at hσ
    subst hσ
    exact ⟨fun t ht => absurd ht (Nat.not_lt_zero _), fun _ _ => rfl, id, rfl, rfl, rfl⟩
  | T + 1, σ, σ', hσ, hT, hev => by
    obtain ⟨e0, x0, o0, f0, d0, p0⟩ := prods_val hsv P e n ev hn hP he T σ _ rfl (by omega) hev
    rw [List.range_succ, List.flatMap_append, runS_append] at hσ
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hσ
    generalize runS sv ((List.range T).flatMap (prodOneL P e n)) σ = σ0 at hσ e0 x0 o0 f0 d0 p0
    have hR : Room (P + 24 * T) 24 := by unfold Room at *; omega
    obtain ⟨e1, x1, o1, f1, d1, p1⟩ := prodOne_val hsv (P + 24 * T) (fun c => e + 24 * (n * T + c)) (ev T) n hn hR
      (fun i => by unfold SepN; omega) σ0 σ' hσ (fun c hc => by rw [x0 _ (by omega)]; exact hev T c (by omega) hc)
    refine ⟨fun t ht => ?_, fun x hx => by rw [x1 x (by unfold SepN; omega), x0 x hx], fun h => o1 (o0 h), by rw [f1, f0],
      by rw [d1, d0], by rw [p1, p0]⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · rw [x1 _ (by unfold SepN; omega)]
      exact e0 t ht
    · exact e1

/-! ## The section's code and its steps -/

/-- The wires' check as `mainG` has it: from the element `1` at `one`, the claim's room, the rows' point at `r` and the reads' four
values at `w`. -/
def wiresPart (p : Plan) (pr one claim r w : Nat) : Gen Unit := do
  let nu ← room 1
  challengeTo nu
  combineTo claim nu ((List.range 4).map fun t => w + 24 * t)
  let r' ← room p.k
  let wires := pr + p.wiresAt
  canonical wires ((p.nch + 1) * p.k + 4 * p.nch)
  roundsG (fRoundW p) wires p.k (p.nch + 1) claim r'
  let e := wires + 24 * (p.nch + 1) * p.k
  take e (24 * (4 * p.nch))
  let prods ← room 4
  for t in [0:4] do
    mulTo (prods + 24 * t) (e + 24 * (p.nch * t)) (e + 24 * (p.nch * t + 1))
    for i in [2:p.nch] do mulTo (prods + 24 * t) (prods + 24 * t) (e + 24 * (p.nch * t + i))
  let sum ← room 1
  combineTo sum nu ((List.range 4).map fun t => prods + 24 * t)
  mulTo sum sum (← eqOf one r r' p.k)
  same sum claim
  mark

/-- The places of the reads' four values, and of the four products. -/
def wvAddrs (w : Nat) : List Nat := (List.range 4).map fun t => w + 24 * t
def prodAddrs (P : Nat) : List Nat := (List.range 4).map fun t => P + 24 * t

/-- The rooms of the section: `ν`, the `k` challenges, the four products, their sum, and `eqOf`'s three. -/
def wiresRooms (p : Plan) : Nat := p.k + 9

def wiresL (p : Plan) (pr one claim r w N : Nat) : List Step :=
  [.challenge N] ++ combineL claim N (wvAddrs w) ++ [.canon (pr + p.wiresAt) ((p.nch + 1) * p.k + 4 * p.nch)] ++
    roundsL (fRoundW p) (pr + p.wiresAt) p.k (p.nch + 1) claim (N + 24) ++
    [.take (pr + p.wiresAt + 24 * (p.nch + 1) * p.k) (24 * (4 * p.nch))] ++
    prodsL (N + 24 * (p.k + 1)) (pr + p.wiresAt + 24 * (p.nch + 1) * p.k) p.nch ++
    combineL (N + 24 * (p.k + 5)) N (prodAddrs (N + 24 * (p.k + 1))) ++ eqOfL one r (N + 24) p.k (N + 24 * (p.k + 6)) ++
    [.op .mul (N + 24 * (p.k + 5)) (N + 24 * (p.k + 5)) (N + 24 * (p.k + 6)), .same (N + 24 * (p.k + 5)) claim]

theorem wiresPart_makes (p : Plan) (pr one claim r w N : Nat) (hc : claim < N) (hN : N + 24 * wiresRooms p ≤ pr) :
    Makes false (wiresPart p pr one claim r w) N () (wiresL p pr one claim r w N) (wiresRooms p) := by
  unfold wiresRooms at hN
  unfold wiresPart
  refine makes_congr (
    makes_bind (N + 24) (makes_room false N 1) (by omega) <|
    makes_bind0 (makes_put false _ _) <|
    makes_bind0 (makes_combineTo false _ _ _ _ (by omega)) <|
    makes_bind (N + 24 * (p.k + 1)) (makes_room false _ p.k) (by omega) <|
    makes_bind0 (makes_put false _ _) <|
    makes_bind0 (makes_roundsG false _ _ _ _ _ _ _) <|
    makes_bind0 (makes_put false _ _) <|
    makes_bind (N + 24 * (p.k + 5)) (makes_room false _ 4) (by omega) <|
    makes_bind0 (makes_forIn_range0 false 0 4 _ _
      (prodOneL (N + 24 * (p.k + 1)) (pr + p.wiresAt + 24 * (p.nch + 1) * p.k) p.nch) (fun j hj =>
        makes_congr (makes_bind0 (makes_mulTo false _ _ _ _ (by omega)) (makes_bind0 (makes_forIn_range0 false 2 p.nch _ _
          (fun i => [.op .mul (N + 24 * (p.k + 1) + 24 * (0 + j)) (N + 24 * (p.k + 1) + 24 * (0 + j))
            (pr + p.wiresAt + 24 * (p.nch + 1) * p.k + 24 * (p.nch * (0 + j) + (2 + i)))])
          (fun i _ => makes_bind0 (makes_mulTo false _ _ _ _ (by omega)) (makes_pure false _ _))) (makes_pure false _ _)))
          (by simp only [prodOneL, Nat.zero_add, List.append_nil, List.singleton_append]) rfl)) <|
    makes_bind (N + 24 * (p.k + 6)) (makes_room false _ 1) (by omega) <|
    makes_bind0 (makes_combineTo false _ _ _ _ (by omega)) <|
    makes_bind (N + 24 * (p.k + 9)) (makes_eqOf false _ _ _ _ _ (fun i hi => by omega)) (by omega) <|
    makes_bind0 (makes_mulTo false _ _ _ _ (by omega)) <|
    makes_bind0 (makes_put false _ _) (makes_mark false _)) ?_ ?_
  · simp only [wiresL, wvAddrs, prodAddrs, prodsL, Nat.sub_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
      Bool.false_eq_true, ↓reduceIte]
  · unfold wiresRooms; omega

/-! ## The coins and what the proof sends -/

/-- Where the wires' part of the proof is in the input. -/
def wiresAddr (p : Plan) : Nat := proofAt + p.wiresAt

/-- `ν`: the challenge of the digest `dig` the section starts from, as it is. -/
def nuC (dig : List UInt8) : Ext := coinOf dig
/-- The rounds' challenges (`CoinsH.r2`). -/
def r2C (p : Plan) (I : Bytes) (dig : List UInt8) (i : Nat) : Ext := coinOf (rDig I (wiresAddr p) (p.nch + 1) dig (i + 1))
def coinsR2 (p : Plan) (I : Bytes) (dig : List UInt8) : List Ext := (List.range p.k).map (r2C p I dig)

/-- Coefficient `j` of round `i` that the proof sends: `c0, c2, …, c_(nch + 1)`. -/
def wiresCoef (p : Plan) (I : Bytes) (i j : Nat) : Ext := elt I (wiresAddr p + 24 * (p.nch + 1) * i + 24 * j)
/-- The claim the wires' check starts from: `Σ_t ν^t w_t`. -/
def claim0Wires (dig : List UInt8) (w : Nat → Ext) : Ext := Dsig.LastProof.combine (nuC dig) ((List.range 4).map w)
/-- The wires' round polynomials (`SentH.wires`). -/
def sentWires (p : Plan) (I : Bytes) (dig : List UInt8) (w : Nat → Ext) : List Ext → UniPoly Ext :=
  sentPoly (wiresCoef p I) (p.nch + 1) (claim0Wires dig w)
/-- The `4 nch` values: factor `c` of slot `t` (`SentH.e`). -/
def eWires (p : Plan) (I : Bytes) (t c : Nat) : Ext := elt I (wiresAddr p + 24 * (p.nch + 1) * p.k + 24 * (p.nch * t + c))
/-- The claim the rounds end on. -/
def claimWires (p : Plan) (I : Bytes) (dig : List UInt8) (w : Nat → Ext) : Ext :=
  claimsN (wiresCoef p I) (r2C p I dig) (p.nch + 1) (claim0Wires dig w) p.k
/-- The transcript after the section: after the rounds, the `4 nch` values. -/
def digWires (p : Plan) (I : Bytes) (dig : List UInt8) : List UInt8 :=
  sha (rDig I (wiresAddr p) (p.nch + 1) dig p.k ++
    SolanaLift.Asm.bytesAt I (adr (wiresAddr p + 24 * (p.nch + 1) * p.k)) (24 * (4 * p.nch)))

/-! ## The section over the values -/

/-- What the values are after the section. -/
structure WiresVals (p : Plan) (I : Bytes) (dg : List UInt8) (w r : Nat → Ext) (N C : Nat) (σ0 σ : VSt) : Prop where
  ok : σ0.ok → σ.ok
  wires : σ.facts → σ0.facts ∧ scRun (sentWires p I dg w) (fun _ => p.nch + 1) [] (claim0Wires dg w) (coinsR2 p I dg) =
    some (CommRingOps.mul (mle (eqTab ((List.range p.k).map r)) (coinsR2 p I dg))
      (Dsig.LastProof.combine (nuC dg) ((List.range 4).map fun t => Dsig.LastProof.prodTo (eWires p I t) p.nch)))
  dig : σ.dig = digWires p I dg
  pool : σ.pool = σ0.pool
  nu : σ.elts N = some (nuC dg)
  r2 : ∀ i, i < p.k → σ.elts (N + 24 + 24 * i) = some (r2C p I dg i)
  prods : ∀ t, t < 4 → σ.elts (N + 24 * (p.k + 1) + 24 * t) = some (Dsig.LastProof.prodTo (eWires p I t) p.nch)
  claim : σ.elts C = some (claimWires p I dg w)
  sent : ∀ j, j < (p.nch + 1) * p.k + 4 * p.nch → σ.elts (wiresAddr p + 24 * j) = some (elt I (wiresAddr p + 24 * j))
  frame : ∀ x, (x + 24 ≤ C ∨ C + 24 ≤ x) → (x + 24 ≤ N ∨ N + 24 * wiresRooms p ≤ x) →
    (x < wiresAddr p ∨ wiresAddr p + 24 * ((p.nch + 1) * p.k + 4 * p.nch) ≤ x) → σ.elts x = σ0.elts x

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4000 in
/-- **The wires' check over the values.** From values whose digest is `dig`, with `1` at `O`, the rows' point `rv` at `R`, the reads'
four values `wv` at `W` (in the input), the rooms `O`, `C`, `R` before the section's and these before the input:
every step finds known what it reads, and what the check found is `AcceptsH`'s `wires`. -/
theorem wires_vals {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (p : Plan) (dig : List UInt8)
    (wv rv : Nat → Ext) (O C R W N : Nat) (σ0 σ : VSt) (hk : p.nch ≤ 12)
    (hfit : wiresAddr p + 24 * ((p.nch + 1) * p.k + 4 * p.nch) ≤ 2 ^ 64) (hO : heap + 128 ≤ O) (hOC : O + 24 ≤ C)
    (hCR : C + 24 ≤ R) (hRN : R + 24 * p.k ≤ N) (hroom : N + 24 * wiresRooms p ≤ input)
    (hW : input ≤ W)
    (hone : σ0.elts O = some (natToRing 1)) (hr : ∀ i, i < p.k → σ0.elts (R + 24 * i) = some (rv i))
    (hw : ∀ t, t < 4 → σ0.elts (W + 24 * t) = some (wv t)) (hdig : σ0.dig = dig)
    (hσ : runS sv (wiresL p proofAt O C R W N) σ0 = σ) : WiresVals p I dig wv rv N C σ0 σ := by
  subst hdig
  have hpr : proofAt = input + 472 := rfl
  have hhi : input = heap + 4294967296 := rfl
  have hh : heap = 12884901888 := rfl
  have hn : p.nch = (p.k + 6) / 2 := rfl
  have hk' : p.k ≤ 19 := by omega
  have hWA : wiresAddr p = proofAt + p.wiresAt := rfl
  have hRR : wiresRooms p = p.k + 9 := rfl
  -- the products the arithmetic needs, as atoms
  have hKm : 24 * (p.nch + 1) * p.k = 24 * ((p.nch + 1) * p.k) := Nat.mul_assoc _ _ _
  have hKb : (p.nch + 1) * p.k ≤ 13 * 19 := Nat.mul_le_mul (by omega) hk'
  have hrow : ∀ i, i < p.k → 24 * (p.nch + 1) * i = 24 * ((p.nch + 1) * i) ∧ (p.nch + 1) * i + (p.nch + 1) ≤ (p.nch + 1) * p.k :=
    fun i hi => ⟨Nat.mul_assoc _ _ _, by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi⟩
  have hslot : ∀ t, t < 4 → p.nch * t + p.nch ≤ 4 * p.nch := fun t ht => by
    rw [← Nat.mul_succ, Nat.mul_comm 4]; exact Nat.mul_le_mul_left _ ht
  -- the arithmetic the steps need, while the context is small
  have aw1 : input ≤ proofAt + p.wiresAt := by omega
  have aw2 : 1 ≤ (p.nch + 1) * p.k + 4 * p.nch := by omega
  have aw3 : (p.nch + 1) * p.k + 4 * p.nch < 2 ^ 32 := by omega
  have aw4 : proofAt + p.wiresAt + 24 * ((p.nch + 1) * p.k + 4 * p.nch) ≤ 2 ^ 64 := hfit
  have aw5 : input ≤ proofAt + p.wiresAt + 24 * (p.nch + 1) * p.k := by omega
  have aw6 : proofAt + p.wiresAt + 24 * (p.nch + 1) * p.k + 24 * (4 * p.nch) ≤ 2 ^ 64 :=
    Nat.le_trans (by omega : _ ≤ wiresAddr p + 24 * ((p.nch + 1) * p.k + 4 * p.nch)) hfit
  have aw7 : 24 * (4 * p.nch) < 2 ^ 32 := by omega
  have aw9 : 24 * (p.nch + 1) < 2 ^ 31 := by omega
  have aw8 : proofAt + p.wiresAt + 24 * (p.nch + 1) * p.k ≤ 2 ^ 64 :=
    Nat.le_trans (by omega : _ ≤ wiresAddr p + 24 * ((p.nch + 1) * p.k + 4 * p.nch)) hfit
  simp only [wiresL, runS_append] at hσ
  -- `ν`
  rw [runS_flat hsv _ _ σ0 rfl, runS_nil] at hσ
  obtain ⟨aA, xA, oA, fA, dA, pA⟩ := challenge_put E I N σ0
  generalize Step.val1 E I (.challenge N) σ0 = σA at hσ aA xA oA fA dA pA
  have wA : ∀ t, t < 4 → σA.elts (W + 24 * t) = some (wv t) := fun t ht => by rw [xA _ (by omega)]; exact hw t ht
  -- the claim `Σ_t ν^t w_t`
  obtain ⟨eB, xB, oB, fB, dB, pB⟩ := combine_val hsv C N (coinOf σ0.dig) σA.val (wvAddrs W) σA _ rfl
    (by unfold Room; omega) (by unfold SepN; omega) aA (fun a ha => by
      simp only [wvAddrs, List.mem_map, List.mem_range] at ha
      obtain ⟨t, ht, rfl⟩ := ha
      have h1 := wA t ht
      exact ⟨by rw [h1, VSt.val_of _ h1], by unfold SepN; omega⟩) (by simp [wvAddrs])
  generalize runS sv (combineL C N (wvAddrs W)) σA = σB at hσ eB xB oB fB dB pB
  rw [wvAddrs, map_range_congr 4 (fun t => W + 24 * t) σA.val wv (fun t ht => VSt.val_of _ (wA t ht))] at eB
  -- the wires' part known
  rw [runS_flat hsv _ _ σB rfl, runS_nil] at hσ
  generalize hK : Step.val1 E I (.canon (proofAt + p.wiresAt) ((p.nch + 1) * p.k + 4 * p.nch)) σB = σK at hσ
  have eK : σK.elts = (σB.known I (proofAt + p.wiresAt) ((p.nch + 1) * p.k + 4 * p.nch)).elts := by rw [← hK]; rfl
  have pK : σK.pool = σB.pool := by rw [← hK]; rfl
  have dK : σK.dig = σB.dig := by rw [← hK]; rfl
  have oK : σK.ok ↔ σB.ok ∧ (input ≤ proofAt + p.wiresAt ∧ 1 ≤ (p.nch + 1) * p.k + 4 * p.nch ∧
      (p.nch + 1) * p.k + 4 * p.nch < 2 ^ 32 ∧ proofAt + p.wiresAt + 24 * ((p.nch + 1) * p.k + 4 * p.nch) ≤ 2 ^ 64) := by
    rw [← hK]; exact Iff.rfl
  have fK : σK.facts = σB.facts := by rw [← hK]; rfl
  have sentK : ∀ j, j < (p.nch + 1) * p.k + 4 * p.nch → σK.elts (wiresAddr p + 24 * j) = some (elt I (wiresAddr p + 24 * j)) :=
    fun j hj => by rw [eK, VSt.known_in _ _ _ _ _ (by omega) (by omega) (by omega)]
  have claimK : σK.elts C = some (claim0Wires σ0.dig wv) := by
    rw [eK, VSt.known_out _ _ _ _ _ (by omega)]
    exact eB
  -- the rounds
  have hcsK : ∀ i, i < p.k → ∀ j, j < p.nch + 1 →
      σK.elts (proofAt + p.wiresAt + 24 * (p.nch + 1) * i + 24 * j) = some (wiresCoef p I i j) := fun i hi j hj => by
    obtain ⟨h1, h2⟩ := hrow i hi
    have := sentK ((p.nch + 1) * i + j) (by omega)
    rw [show wiresAddr p + 24 * ((p.nch + 1) * i + j) = proofAt + p.wiresAt + 24 * (p.nch + 1) * i + 24 * j by omega] at this
    exact this
  obtain ⟨dR, pR, fR, oR, zR, cR, xR⟩ := rounds_val hsv (fRoundW p) (proofAt + p.wiresAt) (p.nch + 1) C (N + 24) (wiresCoef p I)
    (by omega) aw9 aw1 (by unfold Room; omega) p.k σK _ _ rfl aw8 (by unfold Room; omega) (by omega) hcsK claimK
  generalize runS sv (roundsL (fRoundW p) (proofAt + p.wiresAt) p.k (p.nch + 1) C (N + 24)) σK = σR at hσ dR pR fR oR zR cR xR
  have dK0 : σK.dig = σ0.dig := by rw [dK, dB, dA]
  rw [dK0] at dR zR cR
  -- the `4 nch` values
  rw [runS_flat hsv _ _ σR rfl, runS_nil] at hσ
  generalize hT : Step.val1 E I (.take (proofAt + p.wiresAt + 24 * (p.nch + 1) * p.k) (24 * (4 * p.nch))) σR = σT at hσ
  have eT : σT.elts = σR.elts := by rw [← hT]; rfl
  have pT : σT.pool = σR.pool := by rw [← hT]; rfl
  have dT : σT.dig = sha (σR.dig ++
      SolanaLift.Asm.bytesAt I (adr (proofAt + p.wiresAt + 24 * (p.nch + 1) * p.k)) (24 * (4 * p.nch))) := by rw [← hT]; rfl
  have oT : σT.ok ↔ σR.ok ∧ (input ≤ proofAt + p.wiresAt + 24 * (p.nch + 1) * p.k ∧
      proofAt + p.wiresAt + 24 * (p.nch + 1) * p.k + 24 * (4 * p.nch) ≤ 2 ^ 64 ∧ 24 * (4 * p.nch) < 2 ^ 32) := by
    rw [← hT]; exact Iff.rfl
  have fT : σT.facts = σR.facts := by rw [← hT]; rfl
  -- the products by slot
  have evT : ∀ t c, t < 4 → c < p.nch →
      σT.elts (proofAt + p.wiresAt + 24 * (p.nch + 1) * p.k + 24 * (p.nch * t + c)) = some (eWires p I t c) := fun t c ht hc => by
    have h1 := hslot t ht
    rw [eT, xR _ (by omega) (by omega)]
    have := sentK ((p.nch + 1) * p.k + (p.nch * t + c)) (by omega)
    rw [show wiresAddr p + 24 * ((p.nch + 1) * p.k + (p.nch * t + c)) =
      proofAt + p.wiresAt + 24 * (p.nch + 1) * p.k + 24 * (p.nch * t + c) by omega] at this
    exact this
  unfold prodsL at hσ
  obtain ⟨eP, xP, oP, fP, dP, pP⟩ := prods_val hsv (N + 24 * (p.k + 1)) (proofAt + p.wiresAt + 24 * (p.nch + 1) * p.k) p.nch
    (eWires p I) (by omega) (by unfold Room; omega) (by omega) 4 σT _ rfl (Nat.le_refl 4) evT
  generalize runS sv ((List.range 4).flatMap (prodOneL (N + 24 * (p.k + 1)) (proofAt + p.wiresAt + 24 * (p.nch + 1) * p.k) p.nch))
    σT = σP
    at hσ eP xP oP fP dP pP
  -- their sum by `ν`
  have nuP : σP.elts N = some (coinOf σ0.dig) := by
    rw [xP _ (by omega), eT, xR _ (by omega) (by omega), eK, VSt.known_out _ _ _ _ _ (by omega), xB _ (by unfold SepN; omega)]
    exact aA
  obtain ⟨eS, xS, oS, fS, dS, pS⟩ := combine_val hsv (N + 24 * (p.k + 5)) N _ σP.val (prodAddrs (N + 24 * (p.k + 1))) σP _ rfl
    (by unfold Room; omega) (by unfold SepN; omega) nuP (fun a ha => by
      simp only [prodAddrs, List.mem_map, List.mem_range] at ha
      obtain ⟨t, ht, rfl⟩ := ha
      have h1 := eP t ht
      exact ⟨by rw [h1, VSt.val_of _ h1], by unfold SepN; omega⟩) (by simp [prodAddrs])
  generalize runS sv (combineL (N + 24 * (p.k + 5)) N (prodAddrs (N + 24 * (p.k + 1)))) σP = σS at hσ eS xS oS fS dS pS
  rw [prodAddrs, map_range_congr 4 (fun t => N + 24 * (p.k + 1) + 24 * t) σP.val (fun t => Dsig.LastProof.prodTo (eWires p I t) p.nch)
    (fun t ht => VSt.val_of _ (eP t ht))] at eS
  -- `eq(r, r')`
  have back : ∀ x, (x + 24 ≤ N + 24 * (p.k + 1) ∨ N + 24 * (p.k + 6) ≤ x) → σS.elts x = σT.elts x := fun x h => by
    rw [xS _ (by unfold SepN; omega), xP _ (by omega)]
  have oneS : σS.elts O = some (natToRing 1) := by
    rw [back _ (by omega), eT, xR _ (by omega) (by omega), eK, VSt.known_out _ _ _ _ _ (by omega), xB _ (by unfold SepN; omega),
      xA _ (by omega)]
    exact hone
  have rS : ∀ i, i < p.k → σS.elts (R + 24 * i) = some (rv i) := fun i hi => by
    rw [back _ (by omega), eT, xR _ (by omega) (by omega), eK, VSt.known_out _ _ _ _ _ (by omega), xB _ (by unfold SepN; omega),
      xA _ (by omega)]
    exact hr i hi
  have zS : ∀ i, i < p.k → σS.elts (N + 24 + 24 * i) = some (r2C p I σ0.dig i) := fun i hi => by
    rw [back _ (by omega), eT]
    exact zR i hi
  obtain ⟨eE, xE, oE, fE, dE, pE⟩ := eqOf_val hsv O R (N + 24) (N + 24 * (p.k + 6)) (natToRing 1) rv (r2C p I σ0.dig)
    (by unfold Room; omega) (by omega) p.k σS _ rfl oneS (fun i hi => ⟨rS i hi, zS i hi, by omega, by omega⟩)
  generalize runS sv (eqOfL O R (N + 24) p.k (N + 24 * (p.k + 6))) σS = σE at hσ eE xE oE fE dE pE
  -- `sum := sum eq`, and the check
  have sE : σE.elts (N + 24 * (p.k + 5)) = some (Dsig.LastProof.combine (coinOf σ0.dig)
      ((List.range 4).map fun t => Dsig.LastProof.prodTo (eWires p I t) p.nch)) := by
    rw [xE _ (by omega)]; exact eS
  rw [runS_flat hsv _ _ σE rfl] at hσ
  obtain ⟨eM, xM, oM, fM, dM, pM⟩ := op_put E I .mul (N + 24 * (p.k + 5)) (N + 24 * (p.k + 5)) (N + 24 * (p.k + 6)) σE
  generalize Step.val1 E I (.op .mul (N + 24 * (p.k + 5)) (N + 24 * (p.k + 5)) (N + 24 * (p.k + 6))) σE = σM at hσ eM xM oM fM dM pM
  simp only [FOp.val, VSt.val_of _ sE, VSt.val_of _ eE] at eM
  rw [runS_flat hsv _ _ σM rfl, runS_nil] at hσ
  have toR : ∀ x, (x + 24 ≤ N + 24 * (p.k + 1) ∨ N + 24 * (p.k + 9) ≤ x) → σM.elts x = σR.elts x := fun x h => by
    rw [xM _ (by omega), xE _ (by omega), back _ (by omega), eT]
  have claimM : σM.elts C = some (claimWires p I σ0.dig wv) := by
    rw [toR _ (by omega)]
    exact cR
  have hsame : σ = (σM.need (σM.has (N + 24 * (p.k + 5)) ∧ σM.has C)).fact
      (σM.val (N + 24 * (p.k + 5)) = σM.val C) := hσ.symm
  subst hsame
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- every step found known what it reads
    have sA := oA.mpr ⟨h, by unfold Room; omega⟩
    have sB := oB sA
    have sK := oK.mpr ⟨sB, aw1, aw2, aw3, aw4⟩
    have sR := oR sK
    have sT := oT.mpr ⟨sR, aw5, aw6, aw7⟩
    have sP := oP sT
    have sS := oS sP
    have sQ := oE sS
    have sM := oM.mpr ⟨sQ, by unfold Room; omega, VSt.has_of _ sE, VSt.has_of _ eE, (by intro e; cases e), Or.inl rfl,
      Or.inr (by unfold SepN; omega)⟩
    exact ⟨sM, VSt.has_of _ eM, VSt.has_of _ claimM⟩
  · -- what the check found
    obtain ⟨h0, h1⟩ := h
    refine ⟨?_, ?_⟩
    · have h0' : σM.facts := h0
      rw [fM, fE, fS, fP, fT, fR, fK, fB, fA] at h0'
      exact h0'
    · rw [VSt.val_of _ eM, VSt.val_of _ claimM] at h1
      have e1 : scRun (sentWires p I σ0.dig wv) (fun _ => p.nch + 1) [] (claim0Wires σ0.dig wv) (coinsR2 p I σ0.dig) =
          some (claimWires p I σ0.dig wv) := by
        have := scRun_sent (wiresCoef p I) (p.nch + 1) (claim0Wires σ0.dig wv) (by omega) (coinsR2 p I σ0.dig) []
        rw [List.nil_append] at this
        unfold sentWires claimWires
        rw [claimsN_eq]
        exact this
      rw [e1, ← h1, natToRing_one, eqAcc_eqPoints, mle_eqTab _ _ (by simp [coinsR2]), mul_comm]
      rfl
  · show σM.dig = _
    rw [dM, dE, dS, dP, dT, dR]
    rfl
  · show σM.pool = _
    rw [pM, pE, pS, pP, pT, pR, pK, pB, pA]
  · show σM.elts N = _
    rw [xM _ (by omega), xE _ (by omega), xS _ (by unfold SepN; omega)]
    exact nuP
  · intro i hi
    show σM.elts _ = _
    rw [xM _ (by omega), xE _ (by omega)]
    exact zS i hi
  · intro t ht
    show σM.elts _ = _
    rw [xM _ (by omega), xE _ (by omega), xS _ (by unfold SepN; omega)]
    exact eP t ht
  · exact claimM
  · intro j hj
    show σM.elts _ = _
    rw [toR _ (by omega), xR _ (by omega) (by omega)]
    exact sentK j hj
  · intro x h1 h2 h3
    show σM.elts _ = _
    rw [toR _ (by omega), xR _ h1 (by omega), eK, VSt.known_out _ _ _ _ _ (by omega), xB _ h1, xA _ (by omega)]

#assert_std_axioms SolanaLift.LastProof.prods_val SolanaLift.LastProof.wiresPart_makes SolanaLift.LastProof.wires_vals

end SolanaLift.LastProof
