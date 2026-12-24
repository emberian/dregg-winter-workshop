-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.CellsSpec

/-!
# `SolanaLift.LastProof.ReadsSpec` — the reads' check of `mainG`

The section of `mainG` from `-- The reads:` to `same slots claim` (`readsPart`): the coin `μ` (`muC`, drawn from the digest as it is), the
claim `Σ_j μ^j rd[j / 3][j % 3]` (`combineTo`, Horner, the last first), `k + 5` rounds of two elements (`fRound2`), the seven values
`w 0 .. 3` (`wReads`) and `m 0 .. 2` (`mReads`), and the check `(Σ_t μ^(3t) w_t) (Σ_i μ^i m_i) = claim`. It makes the steps `readsL`
(`readsPart_makes`); over the values (`reads_vals`) every step finds known what it reads, and what the check found is `AcceptsH`'s field
`reads`, of the round polynomials the proof sends (`sentReads`) and the rounds' challenges (`coinsS`):

  `scRun (sentReads p I dig rd) (fun _ => 2) [] (combine μ rd's twelve) (coinsS p I dig) = some (combine μ (w (j / 3) m (j % 3)))`.

The product of the two sums is the combination of the twelve products (`combine_reads`).

Pieces the later sections use: `combineL`, `makes_combineTo`, `combine_val` (`combineTo` over the values is `combine`), `makes_forIn_mem`
(a loop over a list whose body takes no room), `map_range_congr`.

**Where things are afterwards** (the section's rooms from `N`, `readsRooms p = k + 9` of them): `μ` at `N`, the rounds' challenges from
`N + 24`, the claim at `C` (`claimReads`); the reads' part of the proof (`2 (k + 5) + 7` elements from `readsAddr p`) is known where the
proof has it; the transcript is `digReads p I dig`, the pool as before.
-/

namespace SolanaLift.LastProof
open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## `combineTo` -/

/-- The steps of `combineTo d g vals`: the last value, then for each before it, from the last, `d := d g + v`. -/
def combineL (d g : Nat) (vals : List Nat) : List Step :=
  match vals.reverse with
  | [] => []
  | last :: rest => .copy d last :: rest.flatMap fun v => [.op .mul d d g, .op .add d d v]

/-- A loop over a list whose body makes `S x` and takes no room. -/
theorem makes_forIn_mem {β : Type} (m : Bool) (f : β → Unit → Gen (ForInStep Unit)) (S : β → List Step) :
    ∀ (l : List β) (N : Nat), (∀ x ∈ l, Makes m (f x ()) N (.yield ()) (S x) 0) → Makes m (forIn l () f) N () (l.flatMap S) 0
  | [], N, _ => by
    simp only [List.forIn_nil, List.flatMap_nil]
    exact makes_pure m N ()
  | x :: xs, N, h => by
    rw [List.forIn_cons]
    refine makes_congr (makes_bind0 (h x (List.mem_cons_self ..))
      (makes_forIn_mem m f S xs N fun y hy => h y (List.mem_cons_of_mem _ hy))) ?_ rfl
    simp only [List.flatMap_cons]

theorem makes_combineTo (m : Bool) (N d g : Nat) (vals : List Nat) (h : d ≠ g) :
    Makes m (combineTo d g vals) N () (combineL d g vals) 0 := by
  unfold combineTo combineL
  cases vals.reverse with
  | nil => exact makes_pure m N ()
  | cons last rest =>
    refine makes_congr (makes_bind0 (makes_put m N _) (makes_bind0 (makes_forIn_mem m _
      (fun v => [.op .mul d d g, .op .add d d v]) rest N fun v _ =>
        makes_bind0 (makes_mulTo m N d d g h) (makes_bind0 (makes_put m N _) (makes_pure m N _))) (makes_pure m N ()))) ?_ rfl
    simp only [List.append_nil, List.singleton_append]

theorem combine_one (g x : Ext) : Dsig.LastProof.combine g [x] = x := by
  show CommRingOps.add x (CommRingOps.mul g CommRingOps.zero) = x
  rw [mul_zero, add_zero]

theorem combine_cons (g x : Ext) (l : List Ext) :
    Dsig.LastProof.combine g (x :: l) = CommRingOps.add x (CommRingOps.mul g (Dsig.LastProof.combine g l)) := rfl

theorem combine_nil (g : Ext) : Dsig.LastProof.combine g [] = CommRingOps.zero := rfl

/-- Horner's steps over the values: from `combine g l` at `d`, each value `v` of `rest` in turn makes it `d g + v`. -/
theorem horner_val {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (d g : Nat) (gv : Ext) (vf : Nat → Ext)
    (hd : Room d 24) (hg : SepN g d) :
    ∀ (rest : List Nat) (l : List Ext) (σ σ' : VSt), runS sv (rest.flatMap fun v => [.op .mul d d g, .op .add d d v]) σ = σ' →
      σ.elts g = some gv → σ.elts d = some (Dsig.LastProof.combine gv l) → (∀ a ∈ rest, σ.elts a = some (vf a) ∧ SepN a d) →
      σ'.elts d = some (Dsig.LastProof.combine gv ((rest.map vf).reverse ++ l)) ∧ (∀ x, SepN x d → σ'.elts x = σ.elts x) ∧
      (σ.ok → σ'.ok) ∧ σ'.facts = σ.facts ∧ σ'.dig = σ.dig ∧ σ'.pool = σ.pool
  | [], l, σ, σ', hσ, _, hdv, _ => by
    simp only [List.flatMap_nil, runS_nil] at hσ
    subst hσ
    exact ⟨by simpa using hdv, fun _ _ => rfl, id, rfl, rfl, rfl⟩
  | v :: rest, l, σ, σ', hσ, hgv, hdv, hv => by
    obtain ⟨hva, hvd⟩ := hv v (List.mem_cons_self ..)
    simp only [List.flatMap_cons, runS_append] at hσ
    rw [runS_flat hsv _ _ _ rfl, runS_flat hsv _ _ _ rfl, runS_nil] at hσ
    obtain ⟨e1, x1, o1, f1, d1, p1⟩ := op_put E I .mul d d g σ
    generalize Step.val1 E I (.op .mul d d g) σ = σ1 at hσ e1 x1 o1 f1 d1 p1
    simp only [FOp.val, VSt.val_of _ hgv, VSt.val_of _ hdv] at e1
    have va1 : σ1.elts v = some (vf v) := by rw [x1 _ hvd]; exact hva
    have hg1 : σ1.elts g = some gv := by rw [x1 _ hg]; exact hgv
    obtain ⟨e2, x2, o2, f2, d2, p2⟩ := op_put E I .add d d v σ1
    generalize Step.val1 E I (.op .add d d v) σ1 = σ2 at hσ e2 x2 o2 f2 d2 p2
    simp only [FOp.val, VSt.val_of _ e1, VSt.val_of _ va1] at e2
    have e2' : σ2.elts d = some (Dsig.LastProof.combine gv (vf v :: l)) := by
      rw [e2, combine_cons]
      congr 1
      field_alg
    obtain ⟨eR, xR, oR, fR, dR, pR⟩ := horner_val hsv d g gv vf hd hg rest (vf v :: l) σ2 σ' hσ
      (by rw [x2 _ hg]; exact hg1) e2' (fun a ha => by
        obtain ⟨h1, h2⟩ := hv a (List.mem_cons_of_mem _ ha)
        exact ⟨by rw [x2 _ h2, x1 _ h2]; exact h1, h2⟩)
    refine ⟨by rw [eR]; simp, fun x hx => by rw [xR x hx, x2 x hx, x1 x hx], fun h => oR (o2.mpr ⟨o1.mpr ⟨h, hd,
      VSt.has_of _ hdv, VSt.has_of _ hgv, (by intro e; cases e), Or.inl rfl, Or.inr hg⟩, hd, VSt.has_of _ e1, VSt.has_of _ va1,
      (by intro e; cases e), Or.inl rfl, Or.inr hvd⟩), by rw [fR, f2, f1], by rw [dR, d2, d1], by rw [pR, p2, p1]⟩

/-- **`combineTo` over the values**: `Σ g^i v_i` at `d`, with only `d` written. -/
theorem combine_val {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (d g : Nat) (gv : Ext) (vf : Nat → Ext)
    (vals : List Nat) (σ σ' : VSt) (hσ : runS sv (combineL d g vals) σ = σ') (hd : Room d 24) (hg : SepN g d)
    (hgv : σ.elts g = some gv) (hv : ∀ a ∈ vals, σ.elts a = some (vf a) ∧ SepN a d) (hne : vals ≠ []) :
    σ'.elts d = some (Dsig.LastProof.combine gv (vals.map vf)) ∧ (∀ x, SepN x d → σ'.elts x = σ.elts x) ∧
      (σ.ok → σ'.ok) ∧ σ'.facts = σ.facts ∧ σ'.dig = σ.dig ∧ σ'.pool = σ.pool := by
  unfold combineL at hσ
  split at hσ
  · rename_i h
    exact absurd (List.reverse_eq_nil_iff.mp h) hne
  · rename_i last rest h
    have hmem : ∀ a, a ∈ last :: rest → a ∈ vals := fun a ha => by
      rw [← h] at ha
      exact List.mem_reverse.mp ha
    have hvals : vals = (last :: rest).reverse := by rw [← h, List.reverse_reverse]
    rw [runS_flat hsv _ _ _ rfl] at hσ
    obtain ⟨hl, hld⟩ := hv last (hmem last (List.mem_cons_self ..))
    obtain ⟨e1, x1, o1, f1, d1, p1⟩ := copy_put E I d last σ
    generalize Step.val1 E I (.copy d last) σ = σ1 at hσ e1 x1 o1 f1 d1 p1
    rw [VSt.val_of _ hl] at e1
    have e1' : σ1.elts d = some (Dsig.LastProof.combine gv [vf last]) := by rw [e1, combine_one]
    obtain ⟨eR, xR, oR, fR, dR, pR⟩ := horner_val hsv d g gv vf hd hg rest [vf last] σ1 σ' hσ (by rw [x1 _ hg]; exact hgv) e1'
      (fun a ha => by
        obtain ⟨h1, h2⟩ := hv a (hmem a (List.mem_cons_of_mem _ ha))
        exact ⟨by rw [x1 _ h2]; exact h1, h2⟩)
    refine ⟨by rw [eR, hvals]; simp, fun x hx => by rw [xR x hx, x1 x hx], fun h => oR (o1.mpr ⟨h, hd, VSt.has_of _ hl, Or.inr hld⟩),
      by rw [fR, f1], by rw [dR, d1], by rw [pR, p1]⟩

theorem map_range_congr {α β : Type} (n : Nat) (f : Nat → α) (vf : α → β) (g : Nat → β) (h : ∀ j, j < n → vf (f j) = g j) :
    ((List.range n).map f).map vf = (List.range n).map g := by
  rw [List.map_map]
  exact List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

/-- **The product of the slots' sum and the words' is the combination of the twelve products.** -/
theorem combine_reads (μ : Ext) (w m : Nat → Ext) :
    Dsig.LastProof.combine μ ((List.range 12).map fun j => CommRingOps.mul (w (j / 3)) (m (j % 3))) =
      CommRingOps.mul (Dsig.LastProof.combine (CommRingOps.mul (CommRingOps.mul μ μ) μ) ((List.range 4).map w))
        (Dsig.LastProof.combine μ ((List.range 3).map m)) := by
  rw [show List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] from rfl, show List.range 4 = [0, 1, 2, 3] from rfl,
    show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.map_cons, List.map_nil, Nat.reduceDiv, Nat.reduceMod, combine_cons, combine_nil]
  field_alg

/-! ## The section's code and its steps -/

/-- The reads' check as `mainG` has it, from the claim's room `claim` and the places `rd t i` of the twelve words the rows' check ends
on. -/
def readsPart (p : Plan) (pr claim : Nat) (rd : Nat → Nat → Nat) : Gen Unit := do
  let mu ← room 1
  challengeTo mu
  combineTo claim mu ((List.range 12).map fun j => rd (j / 3) (j % 3))
  let c := p.k + 5
  let a ← room c
  let reads := pr + p.readsAt
  canonical reads (2 * c + 7)
  roundsG fRound2 reads c 2 claim a
  let w := reads + 48 * c
  let m := w + 24 * 4
  take w (24 * 7)
  let mu3 ← fMulNew mu mu
  mulTo mu3 mu3 mu
  let slots ← room 1
  combineTo slots mu3 ((List.range 4).map fun t => w + 24 * t)
  let word ← room 1
  combineTo word mu ((List.range 3).map fun i => m + 24 * i)
  mulTo slots slots word
  same slots claim
  mark

/-- The places of the twelve words, of the four `w` and of the three `m`. -/
def rdAddrs (rd : Nat → Nat → Nat) : List Nat := (List.range 12).map fun j => rd (j / 3) (j % 3)
def wAddrs (p : Plan) (pr : Nat) : List Nat := (List.range 4).map fun t => pr + p.readsAt + 48 * (p.k + 5) + 24 * t
def mAddrs (p : Plan) (pr : Nat) : List Nat := (List.range 3).map fun i => pr + p.readsAt + 48 * (p.k + 5) + 24 * 4 + 24 * i

/-- The rooms of the section: `μ`, the `k + 5` challenges, `μ^3`, the slots' sum and the words'. -/
def readsRooms (p : Plan) : Nat := p.k + 9

def readsL (p : Plan) (pr claim : Nat) (rd : Nat → Nat → Nat) (N : Nat) : List Step :=
  [.challenge N] ++ combineL claim N (rdAddrs rd) ++ [.canon (pr + p.readsAt) (2 * (p.k + 5) + 7)] ++
    roundsL fRound2 (pr + p.readsAt) (p.k + 5) 2 claim (N + 24) ++
    [.take (pr + p.readsAt + 48 * (p.k + 5)) (24 * 7), .op .mul (N + 24 * (p.k + 6)) N N,
      .op .mul (N + 24 * (p.k + 6)) (N + 24 * (p.k + 6)) N] ++
    combineL (N + 24 * (p.k + 7)) (N + 24 * (p.k + 6)) (wAddrs p pr) ++ combineL (N + 24 * (p.k + 8)) N (mAddrs p pr) ++
    [.op .mul (N + 24 * (p.k + 7)) (N + 24 * (p.k + 7)) (N + 24 * (p.k + 8)), .same (N + 24 * (p.k + 7)) claim]

theorem readsPart_makes (p : Plan) (pr claim : Nat) (rd : Nat → Nat → Nat) (N : Nat) (hc : claim < N) :
    Makes false (readsPart p pr claim rd) N () (readsL p pr claim rd N) (readsRooms p) := by
  unfold readsPart
  refine makes_congr (
    makes_bind (N + 24) (makes_room false N 1) (by omega) <|
    makes_bind0 (makes_put false _ _) <|
    makes_bind0 (makes_combineTo false _ _ _ _ (by omega)) <|
    makes_bind (N + 24 * (p.k + 6)) (makes_room false _ (p.k + 5)) (by omega) <|
    makes_bind0 (makes_put false _ _) <|
    makes_bind0 (makes_roundsG false _ _ _ _ _ _ _) <|
    makes_bind0 (makes_put false _ _) <|
    makes_bind (N + 24 * (p.k + 7)) (makes_bind (N + 24 * (p.k + 7)) (makes_room false _ 1) (by omega)
      (makes_bind0 (makes_mulTo false _ _ _ _ (by omega)) (makes_pure false _ _))) (by omega) <|
    makes_bind0 (makes_mulTo false _ _ _ _ (by omega)) <|
    makes_bind (N + 24 * (p.k + 8)) (makes_room false _ 1) (by omega) <|
    makes_bind0 (makes_combineTo false _ _ _ _ (by omega)) <|
    makes_bind (N + 24 * (p.k + 9)) (makes_room false _ 1) (by omega) <|
    makes_bind0 (makes_combineTo false _ _ _ _ (by omega)) <|
    makes_bind0 (makes_mulTo false _ _ _ _ (by omega)) <|
    makes_bind0 (makes_put false _ _) (makes_mark false _)) ?_ ?_
  · simp only [readsL, rdAddrs, wAddrs, mAddrs, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
      Bool.false_eq_true, ↓reduceIte]
  · unfold readsRooms; omega

/-! ## The coins and what the proof sends -/

/-- Where the reads' part of the proof is in the input. -/
def readsAddr (p : Plan) : Nat := proofAt + p.readsAt

/-- `μ`: the challenge of the digest `dig` the section starts from, as it is. -/
def muC (dig : List UInt8) : Ext := coinOf dig
/-- The rounds' challenges (`CoinsH.s`). -/
def sC (p : Plan) (I : Bytes) (dig : List UInt8) (i : Nat) : Ext := coinOf (rDig I (readsAddr p) 2 dig (i + 1))
def coinsS (p : Plan) (I : Bytes) (dig : List UInt8) : List Ext := (List.range (p.k + 5)).map (sC p I dig)

/-- Coefficient `j` of round `i` that the proof sends: `c0, c2`. -/
def readsCoef (p : Plan) (I : Bytes) (i j : Nat) : Ext := elt I (readsAddr p + 24 * 2 * i + 24 * j)
/-- The claim the reads' check starts from: `Σ_j μ^j rd[j / 3][j % 3]`. -/
def claim0Reads (dig : List UInt8) (rd : Nat → Nat → Ext) : Ext :=
  Dsig.LastProof.combine (muC dig) ((List.range 12).map fun j => rd (j / 3) (j % 3))
/-- The reads' round polynomials (`SentH.reads`). -/
def sentReads (p : Plan) (I : Bytes) (dig : List UInt8) (rd : Nat → Nat → Ext) : List Ext → UniPoly Ext :=
  sentPoly (readsCoef p I) 2 (claim0Reads dig rd)
/-- The seven values: `w t` (`SentH.w`) and `m i` (`SentH.m`). -/
def wReads (p : Plan) (I : Bytes) (t : Nat) : Ext := elt I (readsAddr p + 48 * (p.k + 5) + 24 * t)
def mReads (p : Plan) (I : Bytes) (i : Nat) : Ext := elt I (readsAddr p + 48 * (p.k + 5) + 24 * 4 + 24 * i)
/-- The claim the rounds end on. -/
def claimReads (p : Plan) (I : Bytes) (dig : List UInt8) (rd : Nat → Nat → Ext) : Ext :=
  claimsN (readsCoef p I) (sC p I dig) 2 (claim0Reads dig rd) (p.k + 5)
/-- The transcript after the section: after the rounds, the seven values. -/
def digReads (p : Plan) (I : Bytes) (dig : List UInt8) : List UInt8 :=
  sha (rDig I (readsAddr p) 2 dig (p.k + 5) ++ SolanaLift.Asm.bytesAt I (adr (readsAddr p + 48 * (p.k + 5))) (24 * 7))

/-! ## The section over the values -/

/-- What the values are after the section. -/
structure ReadsVals (p : Plan) (I : Bytes) (dg : List UInt8) (rd : Nat → Nat → Ext) (N C : Nat) (σ0 σ : VSt) : Prop where
  ok : σ0.ok → σ.ok
  reads : σ.facts → σ0.facts ∧ scRun (sentReads p I dg rd) (fun _ => 2) [] (claim0Reads dg rd) (coinsS p I dg) =
    some (Dsig.LastProof.combine (muC dg) ((List.range 12).map fun j => CommRingOps.mul (wReads p I (j / 3)) (mReads p I (j % 3))))
  dig : σ.dig = digReads p I dg
  pool : σ.pool = σ0.pool
  mu : σ.elts N = some (muC dg)
  s : ∀ i, i < p.k + 5 → σ.elts (N + 24 + 24 * i) = some (sC p I dg i)
  claim : σ.elts C = some (claimReads p I dg rd)
  sent : ∀ j, j < 2 * (p.k + 5) + 7 → σ.elts (readsAddr p + 24 * j) = some (elt I (readsAddr p + 24 * j))
  frame : ∀ x, (x + 24 ≤ C ∨ C + 24 ≤ x) → (x + 24 ≤ N ∨ N + 24 * readsRooms p ≤ x) →
    (x < readsAddr p ∨ readsAddr p + 24 * (2 * (p.k + 5) + 7) ≤ x) → σ.elts x = σ0.elts x

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4000 in
/-- **The reads' check over the values.** From values whose digest is `dig`, where the twelve words are known at `rd t i` (in the input)
as `rdv t i`, the claim's room `C` lies before the section's rooms and these before the input: every step finds known what it reads, and
what the check found is `AcceptsH`'s `reads`. -/
theorem reads_vals {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (p : Plan) (dig : List UInt8)
    (rd : Nat → Nat → Nat) (rdv : Nat → Nat → Ext) (N C : Nat) (σ0 σ : VSt) (hk : p.nch ≤ 12)
    (hfit : readsAddr p + 24 * (2 * (p.k + 5) + 7) ≤ 2 ^ 64) (hC : Room C 24) (hCN : C + 24 ≤ N)
    (hroom : N + 24 * readsRooms p ≤ input)
    (hrd : ∀ t i, t < 4 → i < 3 → input ≤ rd t i ∧ σ0.elts (rd t i) = some (rdv t i)) (hdig : σ0.dig = dig)
    (hσ : runS sv (readsL p proofAt C rd N) σ0 = σ) : ReadsVals p I dig rdv N C σ0 σ := by
  subst hdig
  have hpr : proofAt = input + 472 := rfl
  have hhi : input = heap + 4294967296 := rfl
  have hh : heap = 12884901888 := rfl
  have hk' : p.k ≤ 19 := by unfold Plan.nch at hk; omega
  have hRA : readsAddr p = proofAt + p.readsAt := rfl
  unfold Room at hC
  have hRR : readsRooms p = p.k + 9 := rfl
  -- the arithmetic the steps need, while the context is small
  have ar1 : input ≤ proofAt + p.readsAt := by omega
  have ar2 : 2 * (p.k + 5) + 7 < 2 ^ 32 := by omega
  have ar3 : proofAt + p.readsAt + 24 * (2 * (p.k + 5) + 7) ≤ 2 ^ 64 := hfit
  have ar4 : input ≤ proofAt + p.readsAt + 48 * (p.k + 5) := by omega
  have ar5 : proofAt + p.readsAt + 48 * (p.k + 5) + 24 * 7 ≤ 2 ^ 64 :=
    Nat.le_trans (by omega : _ ≤ readsAddr p + 24 * (2 * (p.k + 5) + 7)) hfit
  have ar6 : proofAt + p.readsAt + 24 * 2 * (p.k + 5) ≤ 2 ^ 64 :=
    Nat.le_trans (by omega : _ ≤ readsAddr p + 24 * (2 * (p.k + 5) + 7)) hfit
  simp only [readsL, runS_append] at hσ
  -- `μ`
  rw [runS_flat hsv _ _ σ0 rfl, runS_nil] at hσ
  obtain ⟨aA, xA, oA, fA, dA, pA⟩ := challenge_put E I N σ0
  generalize Step.val1 E I (.challenge N) σ0 = σA at hσ aA xA oA fA dA pA
  have rdA : ∀ t i, t < 4 → i < 3 → σA.elts (rd t i) = some (rdv t i) := fun t i ht hi => by
    have := (hrd t i ht hi).1
    rw [xA _ (by omega)]
    exact (hrd t i ht hi).2
  -- the claim `Σ_j μ^j rd[j / 3][j % 3]`
  obtain ⟨eB, xB, oB, fB, dB, pB⟩ := combine_val hsv C N (coinOf σ0.dig) σA.val (rdAddrs rd) σA _ rfl
    (by unfold Room; omega) (by unfold SepN; omega) aA (fun a ha => by
      simp only [rdAddrs, List.mem_map, List.mem_range] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      have h1 := rdA (j / 3) (j % 3) (by omega) (by omega)
      have h2 := (hrd (j / 3) (j % 3) (by omega) (by omega)).1
      exact ⟨by rw [h1, VSt.val_of _ h1], by unfold SepN; omega⟩) (by simp [rdAddrs])
  generalize runS sv (combineL C N (rdAddrs rd)) σA = σB at hσ eB xB oB fB dB pB
  rw [rdAddrs, map_range_congr 12 (fun j => rd (j / 3) (j % 3)) σA.val (fun j => rdv (j / 3) (j % 3))
    (fun j hj => VSt.val_of _ (rdA (j / 3) (j % 3) (by omega) (by omega)))] at eB
  -- the reads' part known
  rw [runS_flat hsv _ _ σB rfl, runS_nil] at hσ
  generalize hK : Step.val1 E I (.canon (proofAt + p.readsAt) (2 * (p.k + 5) + 7)) σB = σK at hσ
  have eK : σK.elts = (σB.known I (proofAt + p.readsAt) (2 * (p.k + 5) + 7)).elts := by rw [← hK]; rfl
  have pK : σK.pool = σB.pool := by rw [← hK]; rfl
  have dK : σK.dig = σB.dig := by rw [← hK]; rfl
  have oK : σK.ok ↔ σB.ok ∧ (input ≤ proofAt + p.readsAt ∧ 1 ≤ 2 * (p.k + 5) + 7 ∧ 2 * (p.k + 5) + 7 < 2 ^ 32 ∧
      proofAt + p.readsAt + 24 * (2 * (p.k + 5) + 7) ≤ 2 ^ 64) := by rw [← hK]; exact Iff.rfl
  have fK : σK.facts = σB.facts := by rw [← hK]; rfl
  have sentK : ∀ j, j < 2 * (p.k + 5) + 7 → σK.elts (readsAddr p + 24 * j) = some (elt I (readsAddr p + 24 * j)) := fun j hj => by
    rw [eK, VSt.known_in _ _ _ _ _ (by omega) (by omega) (by omega)]
  have claimK : σK.elts C = some (claim0Reads σ0.dig rdv) := by
    rw [eK, VSt.known_out _ _ _ _ _ (by omega)]
    exact eB
  -- the rounds
  have hcsK : ∀ i, i < p.k + 5 → ∀ j, j < 2 → σK.elts (proofAt + p.readsAt + 24 * 2 * i + 24 * j) = some (readsCoef p I i j) :=
    fun i hi j hj => by
      have := sentK (2 * i + j) (by omega)
      rw [show readsAddr p + 24 * (2 * i + j) = proofAt + p.readsAt + 24 * 2 * i + 24 * j by omega] at this
      exact this
  obtain ⟨dR, pR, fR, oR, zR, cR, xR⟩ := rounds_val hsv fRound2 (proofAt + p.readsAt) 2 C (N + 24) (readsCoef p I) (by omega)
    (by omega) (by omega) (by unfold Room; omega) (p.k + 5) σK _ _ rfl ar6 (by unfold Room; omega) (by omega) hcsK claimK
  generalize runS sv (roundsL fRound2 (proofAt + p.readsAt) (p.k + 5) 2 C (N + 24)) σK = σR at hσ dR pR fR oR zR cR xR
  have dK0 : σK.dig = σ0.dig := by rw [dK, dB, dA]
  rw [dK0] at dR zR cR
  -- the seven values
  rw [runS_flat hsv _ _ σR rfl] at hσ
  generalize hT : Step.val1 E I (.take (proofAt + p.readsAt + 48 * (p.k + 5)) (24 * 7)) σR = σT at hσ
  have eT : σT.elts = σR.elts := by rw [← hT]; rfl
  have pT : σT.pool = σR.pool := by rw [← hT]; rfl
  have dT : σT.dig = sha (σR.dig ++ SolanaLift.Asm.bytesAt I (adr (proofAt + p.readsAt + 48 * (p.k + 5))) (24 * 7)) := by
    rw [← hT]; rfl
  have oT : σT.ok ↔ σR.ok ∧ (input ≤ proofAt + p.readsAt + 48 * (p.k + 5) ∧
      proofAt + p.readsAt + 48 * (p.k + 5) + 24 * 7 ≤ 2 ^ 64 ∧ 24 * 7 < 2 ^ 32) := by rw [← hT]; exact Iff.rfl
  have fT : σT.facts = σR.facts := by rw [← hT]; rfl
  -- `μ^3`
  have muT : σT.elts N = some (coinOf σ0.dig) := by
    rw [eT, xR _ (by omega) (by omega), eK, VSt.known_out _ _ _ _ _ (by omega), xB _ (by unfold SepN; omega)]
    exact aA
  rw [runS_flat hsv _ _ σT rfl] at hσ
  obtain ⟨eF, xF, oF, fF, dF, pF⟩ := op_put E I .mul (N + 24 * (p.k + 6)) N N σT
  generalize Step.val1 E I (.op .mul (N + 24 * (p.k + 6)) N N) σT = σF at hσ eF xF oF fF dF pF
  simp only [FOp.val, VSt.val_of _ muT] at eF
  have muF : σF.elts N = some (coinOf σ0.dig) := by rw [xF _ (by omega)]; exact muT
  rw [runS_flat hsv _ _ σF rfl, runS_nil] at hσ
  obtain ⟨eG, xG, oG, fG, dG, pG⟩ := op_put E I .mul (N + 24 * (p.k + 6)) (N + 24 * (p.k + 6)) N σF
  generalize Step.val1 E I (.op .mul (N + 24 * (p.k + 6)) (N + 24 * (p.k + 6)) N) σF = σG at hσ eG xG oG fG dG pG
  simp only [FOp.val, VSt.val_of _ muF, VSt.val_of _ eF] at eG
  -- the slots' sum
  have wG : ∀ t, t < 4 → σG.elts (proofAt + p.readsAt + 48 * (p.k + 5) + 24 * t) = some (wReads p I t) := fun t ht => by
    rw [xG _ (by omega), xF _ (by omega), eT, xR _ (by omega) (by omega)]
    have := sentK (2 * (p.k + 5) + t) (by omega)
    rw [show readsAddr p + 24 * (2 * (p.k + 5) + t) = proofAt + p.readsAt + 48 * (p.k + 5) + 24 * t by omega] at this
    exact this
  obtain ⟨eH, xH, oH, fH, dH, pH⟩ := combine_val hsv (N + 24 * (p.k + 7)) (N + 24 * (p.k + 6)) _ σG.val (wAddrs p proofAt) σG _ rfl
    (by unfold Room; omega) (by unfold SepN; omega) eG (fun a ha => by
      simp only [wAddrs, List.mem_map, List.mem_range] at ha
      obtain ⟨t, ht, rfl⟩ := ha
      have h1 := wG t ht
      exact ⟨by rw [h1, VSt.val_of _ h1], by unfold SepN; omega⟩) (by simp [wAddrs])
  generalize runS sv (combineL (N + 24 * (p.k + 7)) (N + 24 * (p.k + 6)) (wAddrs p proofAt)) σG = σH at hσ eH xH oH fH dH pH
  rw [wAddrs, map_range_congr 4 (fun t => proofAt + p.readsAt + 48 * (p.k + 5) + 24 * t) σG.val (wReads p I) (fun t ht => VSt.val_of _ (wG t ht))] at eH
  -- the words' sum
  have muH : σH.elts N = some (coinOf σ0.dig) := by rw [xH _ (by unfold SepN; omega), xG _ (by omega)]; exact muF
  have mH : ∀ i, i < 3 → σH.elts (proofAt + p.readsAt + 48 * (p.k + 5) + 24 * 4 + 24 * i) = some (mReads p I i) := fun i hi => by
    rw [xH _ (by unfold SepN; omega), xG _ (by omega), xF _ (by omega), eT, xR _ (by omega) (by omega)]
    have := sentK (2 * (p.k + 5) + 4 + i) (by omega)
    rw [show readsAddr p + 24 * (2 * (p.k + 5) + 4 + i) = proofAt + p.readsAt + 48 * (p.k + 5) + 24 * 4 + 24 * i by omega] at this
    exact this
  obtain ⟨eW, xW, oW, fW, dW, pW⟩ := combine_val hsv (N + 24 * (p.k + 8)) N _ σH.val (mAddrs p proofAt) σH _ rfl
    (by unfold Room; omega) (by unfold SepN; omega) muH (fun a ha => by
      simp only [mAddrs, List.mem_map, List.mem_range] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      have h1 := mH i hi
      exact ⟨by rw [h1, VSt.val_of _ h1], by unfold SepN; omega⟩) (by simp [mAddrs])
  generalize runS sv (combineL (N + 24 * (p.k + 8)) N (mAddrs p proofAt)) σH = σW at hσ eW xW oW fW dW pW
  rw [mAddrs, map_range_congr 3 (fun i => proofAt + p.readsAt + 48 * (p.k + 5) + 24 * 4 + 24 * i) σH.val (mReads p I) (fun i hi => VSt.val_of _ (mH i hi))] at eW
  -- their product, and the check
  have sW : σW.elts (N + 24 * (p.k + 7)) = some (Dsig.LastProof.combine (CommRingOps.mul (CommRingOps.mul
      (coinOf σ0.dig) (coinOf σ0.dig)) (coinOf σ0.dig)) ((List.range 4).map (wReads p I))) := by
    rw [xW _ (by unfold SepN; omega)]; exact eH
  rw [runS_flat hsv _ _ σW rfl] at hσ
  obtain ⟨eI, xI, oI, fI, dI, pI⟩ := op_put E I .mul (N + 24 * (p.k + 7)) (N + 24 * (p.k + 7)) (N + 24 * (p.k + 8)) σW
  generalize Step.val1 E I (.op .mul (N + 24 * (p.k + 7)) (N + 24 * (p.k + 7)) (N + 24 * (p.k + 8))) σW = σI at hσ eI xI oI fI dI pI
  simp only [FOp.val, VSt.val_of _ sW, VSt.val_of _ eW] at eI
  rw [runS_flat hsv _ _ σI rfl, runS_nil] at hσ
  have claimI : σI.elts C = some (claimReads p I σ0.dig rdv) := by
    rw [xI _ (by omega), xW _ (by unfold SepN; omega), xH _ (by unfold SepN; omega), xG _ (by omega), xF _ (by omega), eT]
    exact cR
  have hsame : σ = (σI.need (σI.has (N + 24 * (p.k + 7)) ∧ σI.has C)).fact
      (σI.val (N + 24 * (p.k + 7)) = σI.val C) := hσ.symm
  subst hsame
  -- back through the section
  have back : ∀ x, (x + 24 ≤ N + 24 * (p.k + 6) ∨ N + 24 * (p.k + 9) ≤ x) → σI.elts x = σR.elts x := fun x h2 => by
    rw [xI _ (by omega), xW _ (by unfold SepN; omega), xH _ (by unfold SepN; omega), xG _ (by omega), xF _ (by omega), eT]
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- every step found known what it reads
    have sA := oA.mpr ⟨h, by unfold Room; omega⟩
    have sB := oB sA
    have sK := oK.mpr ⟨sB, ar1, by omega, ar2, ar3⟩
    have sR := oR sK
    have sT := oT.mpr ⟨sR, ar4, ar5, by decide⟩
    have sF := oF.mpr ⟨sT, by unfold Room; omega, VSt.has_of _ muT, VSt.has_of _ muT, (by intro e; cases e),
      Or.inr (by unfold SepN; omega), Or.inr (by unfold SepN; omega)⟩
    have sG := oG.mpr ⟨sF, by unfold Room; omega, VSt.has_of _ eF, VSt.has_of _ muF, (by intro e; cases e), Or.inl rfl,
      Or.inr (by unfold SepN; omega)⟩
    have sH := oH sG
    have sW' := oW sH
    have sI := oI.mpr ⟨sW', by unfold Room; omega, VSt.has_of _ sW, VSt.has_of _ eW, (by intro e; cases e), Or.inl rfl,
      Or.inr (by unfold SepN; omega)⟩
    exact ⟨sI, VSt.has_of _ eI, VSt.has_of _ claimI⟩
  · -- what the check found
    obtain ⟨h0, h1⟩ := h
    refine ⟨?_, ?_⟩
    · have h0' : σI.facts := h0
      rw [fI, fW, fH, fG, fF, fT, fR, fK, fB, fA] at h0'
      exact h0'
    · rw [VSt.val_of _ eI, VSt.val_of _ claimI] at h1
      have e1 : scRun (sentReads p I σ0.dig rdv) (fun _ => 2) [] (claim0Reads σ0.dig rdv) (coinsS p I σ0.dig) =
          some (claimReads p I σ0.dig rdv) := by
        have := scRun_sent (readsCoef p I) 2 (claim0Reads σ0.dig rdv) (by omega) (coinsS p I σ0.dig) []
        rw [List.nil_append] at this
        unfold sentReads claimReads
        rw [claimsN_eq]
        exact this
      rw [e1, combine_reads (muC σ0.dig) (wReads p I) (mReads p I)]
      exact congrArg some h1.symm
  · show σI.dig = _
    rw [dI, dW, dH, dG, dF, dT, dR]
    rfl
  · show σI.pool = _
    rw [pI, pW, pH, pG, pF, pT, pR, pK, pB, pA]
  · show σI.elts N = _
    rw [xI _ (by omega), xW _ (by unfold SepN; omega)]
    exact muH
  · intro i hi
    show σI.elts _ = _
    rw [back _ (by omega)]
    exact zR i hi
  · exact claimI
  · intro j hj
    show σI.elts _ = _
    rw [back _ (by omega), xR _ (by omega) (by omega)]
    exact sentK j hj
  · intro x h1 h2 h3
    show σI.elts _ = _
    rw [back _ (by omega), xR _ h1 (by omega), eK, VSt.known_out _ _ _ _ _ (by omega), xB _ h1, xA _ (by omega)]

#assert_std_axioms SolanaLift.LastProof.makes_combineTo SolanaLift.LastProof.combine_val SolanaLift.LastProof.combine_reads
  SolanaLift.LastProof.readsPart_makes SolanaLift.LastProof.reads_vals

end SolanaLift.LastProof
