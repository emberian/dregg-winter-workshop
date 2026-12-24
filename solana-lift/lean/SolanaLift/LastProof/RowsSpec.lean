-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.CellsSpec
import PanZk.Zkvm.LastProofAccepted

/-!
# `SolanaLift.LastProof.RowsSpec` — the rows' check and the public rows, over the values

Two sections of `mainG` (`SolanaLift.LastProof.Wired`), each as the code it is (`rowsG`, `pubG`), the steps it makes (`rowsG_makes`,
`pubG_makes`) and what those steps do over the values (`rows_vals`, `pub_vals`).

**The rows' check** (`rowsG`): the coins `ξ` (`xiC`: one from the digest as it is, three drawn) and `ρ` (`rhoC`, `k` drawn), the powers of
`β` below the 64th and `β^64, β^128, β^256`, the modulus `X^64 + X^4 + X^3 + X + 1` at `β`, the `k` rounds of four elements and their
challenges `r` (`rowsRC`), the twenty values taken in, and the check of the row's form against the claim. What it found (`rows_vals`) is
`AcceptsH`'s field `rows`:

  `scRun (sentRows p I) (fun _ => 4) [] zero (coinsRows p I dig) = some (mul (mle (eqTab (coinsRho p dig)) (coinsRows p I dig))
     (mul (sub one (rawRows p I)) (rowForm β (m64E β) (rdRows p I 0) … (qRows p I) (kapRows p I) (svRows p I) (cpRows p I) (cmRows p I)
       (vRows p I) (hRows p I))))`,

the program's sum of products by `1, β^128, β^256` being `rowForm` (`form_val`). **The public rows** (`pubG`): `γ`, the table `eq(ξ, ·)`
and the 39 words of the statement by `fWord`; the value at `pub` is `pubE β ξ (pubOf (stmtOf I))` (`pub_vals`).

The straight code between the loops is run over the values at once (`RowsSpec.straight_val`): steps that write rooms of the heap, each
`heap + 128 + 24 i`, keep every other such room and the input, so what they leave is a function of addresses (`RowsSpec.evalL`).
-/

namespace SolanaLift.LastProof
open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

namespace RowsSpec

/-- A room of the heap as `mainG` takes them: `heap + 128 + 24 i`. -/
def RoomA (d : Nat) : Prop := heap + 128 ≤ d ∧ d + 24 ≤ input ∧ d % 24 = 8

/-- An address whose value is followed: such a room, or one of the input. -/
def Tracked (x : Nat) : Prop := RoomA x ∨ input ≤ x

theorem heap_eq : heap = 12884901888 := rfl
theorem input_eq : input = 17179869184 := rfl

theorem sep_U {d x : Nat} (hd : RoomA d) (hx : Tracked x) : x = d ∨ SepN x d := by
  have := heap_eq
  have := input_eq
  unfold Tracked RoomA at hx
  unfold RoomA at hd
  unfold SepN
  omega

theorem two_pow_64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide

theorem roomA_of {N x : Nat} (hN : RoomA N) (h1 : N ≤ x) (h2 : x + 24 ≤ input) (h3 : (x - N) % 24 = 0) : RoomA x := by
  unfold RoomA at *
  omega

/-- `ρ` with `v` at `d`. -/
def updO (ρ : Nat → Option Ext) (d : Nat) (v : Ext) : Nat → Option Ext := fun x => if x = d then some v else ρ x

def vO (ρ : Nat → Option Ext) (a : Nat) : Ext := (ρ a).getD CommRingOps.zero

/-- What operations and copies leave, as a function of addresses. -/
def evalL : List Step → (Nat → Option Ext) → Nat → Option Ext
  | [], ρ => ρ
  | .op o d a b :: L, ρ => evalL L (updO ρ d (o.val (vO ρ d) (vO ρ a) (vO ρ b)))
  | .copy d a :: L, ρ => evalL L (updO ρ d (vO ρ a))
  | _ :: L, ρ => evalL L ρ

/-- Operations and copies into rooms between `lo` and `hi`, reading rooms or the input. -/
def Shape (lo hi : Nat) : List Step → Prop
  | [] => True
  | .op o d a b :: L => RoomA d ∧ lo ≤ d ∧ d + 24 ≤ hi ∧ Tracked a ∧ Tracked b ∧ (b = d → o = .add ∨ o = .sub) ∧ Shape lo hi L
  | .copy d a :: L => RoomA d ∧ lo ≤ d ∧ d + 24 ≤ hi ∧ Tracked a ∧ Shape lo hi L
  | _ :: _ => False

/-- What every step reads is known, step by step. -/
def Known : List Step → (Nat → Option Ext) → Prop
  | [], _ => True
  | .op o d a b :: L, ρ => (ρ a).isSome = true ∧ (ρ b).isSome = true ∧ (o = .mulAdd → (ρ d).isSome = true) ∧
      Known L (updO ρ d (o.val (vO ρ d) (vO ρ a) (vO ρ b)))
  | .copy d a :: L, ρ => (ρ a).isSome = true ∧ Known L (updO ρ d (vO ρ a))
  | _ :: L, ρ => Known L ρ

/-- What straight code did. -/
structure Straight (σ σ' : VSt) (lo hi : Nat) (ρ' : Nat → Option Ext) (K : Prop) : Prop where
  at_ : ∀ x, Tracked x → σ'.elts x = ρ' x
  far : ∀ x, x + 24 ≤ lo ∨ hi ≤ x → σ'.elts x = σ.elts x
  ok : σ.ok → K → σ'.ok
  facts : σ'.facts = σ.facts
  dig : σ'.dig = σ.dig
  pool : σ'.pool = σ.pool

/-- **Straight code over the values**: where the values at rooms and in the input are `ρ`, after the steps they are `evalL L ρ`. -/
theorem straight_val {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (lo hi : Nat) :
    ∀ (L : List Step) (σ : VSt) (ρ : Nat → Option Ext), Shape lo hi L → (∀ x, Tracked x → σ.elts x = ρ x) →
      Straight σ (runS sv L σ) lo hi (evalL L ρ) (Known L ρ)
  | [], σ, ρ, _, h => ⟨h, fun _ _ => rfl, fun h _ => h, rfl, rfl, rfl⟩
  | s :: L, σ, ρ, hs, h => by
    cases s
    case op o d a b =>
      obtain ⟨hd, hlo, hhi, ha, hb, hbd, hL⟩ := hs
      obtain ⟨e1, x1, o1, f1, d1, p1⟩ := op_put E I o d a b σ
      have hv : o.val (σ.val d) (σ.val a) (σ.val b) = o.val (vO ρ d) (vO ρ a) (vO ρ b) := by
        simp only [VSt.val, vO, h d (Or.inl hd), h a ha, h b hb]
      rw [hv] at e1
      have h' : ∀ x, Tracked x → (Step.val1 E I (.op o d a b) σ).elts x = updO ρ d (o.val (vO ρ d) (vO ρ a) (vO ρ b)) x := by
        intro x hx
        unfold updO
        by_cases hxd : x = d
        · subst hxd
          rw [if_pos rfl]
          exact e1
        · rw [if_neg hxd]
          rcases sep_U hd hx with e | sp
          · exact absurd e hxd
          · rw [x1 x sp]
            exact h x hx
      have ih := straight_val hsv lo hi L _ _ hL h'
      rw [runS_flat hsv _ _ _ rfl]
      refine ⟨ih.at_, fun x hx => ?_, fun ho hk => ?_, by rw [ih.facts, f1], by rw [ih.dig, d1], by rw [ih.pool, p1]⟩
      · rw [ih.far x hx]
        exact x1 x (by omega)
      · obtain ⟨ka, kb, kd, kL⟩ := hk
        refine ih.ok (o1.mpr ⟨ho, ⟨hd.1, hd.2.1⟩, ?_, ?_, ?_, sep_U hd ha, ?_⟩) kL
        · show (σ.elts a).isSome = true
          rw [h a ha]
          exact ka
        · show (σ.elts b).isSome = true
          rw [h b hb]
          exact kb
        · intro hm
          show (σ.elts d).isSome = true
          rw [h d (Or.inl hd)]
          exact kd hm
        · rcases sep_U hd hb with e | sp
          · exact Or.inl ⟨hbd e, e⟩
          · exact Or.inr sp
    case copy d a =>
      obtain ⟨hd, hlo, hhi, ha, hL⟩ := hs
      obtain ⟨e1, x1, o1, f1, d1, p1⟩ := copy_put E I d a σ
      have hv : σ.val a = vO ρ a := by simp only [VSt.val, vO, h a ha]
      rw [hv] at e1
      have h' : ∀ x, Tracked x → (Step.val1 E I (.copy d a) σ).elts x = updO ρ d (vO ρ a) x := by
        intro x hx
        unfold updO
        by_cases hxd : x = d
        · subst hxd
          rw [if_pos rfl]
          exact e1
        · rw [if_neg hxd]
          rcases sep_U hd hx with e | sp
          · exact absurd e hxd
          · rw [x1 x sp]
            exact h x hx
      have ih := straight_val hsv lo hi L _ _ hL h'
      rw [runS_flat hsv _ _ _ rfl]
      refine ⟨ih.at_, fun x hx => ?_, fun ho hk => ?_, by rw [ih.facts, f1], by rw [ih.dig, d1], by rw [ih.pool, p1]⟩
      · rw [ih.far x hx]
        exact x1 x (by omega)
      · obtain ⟨ka, kL⟩ := hk
        refine ih.ok (o1.mpr ⟨ho, ⟨hd.1, hd.2.1⟩, ?_, sep_U hd ha⟩) kL
        show (σ.elts a).isSome = true
        rw [h a ha]
        exact ka
    all_goals exact (hs : False).elim

/-! ## The powers of `β` -/

/-- `P + 24 (j + 1) := P + 24 j · β`, `m` times. -/
def powL (P B m : Nat) : List Step := (List.range m).flatMap fun j => [.op .mul (P + 24 * (j + 1)) (P + 24 * j) B]

theorem pow_val {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (P B : Nat) (β : Ext)
    (hP : heap + 128 ≤ P) (hB : B + 24 ≤ P) :
    ∀ (m : Nat) (σ σ' : VSt), runS sv (powL P B m) σ = σ' → P + 24 * (m + 1) ≤ input → σ.elts B = some β →
      σ.elts P = some CommRingOps.one →
      (∀ i, i ≤ m → σ'.elts (P + 24 * i) = some (ringPow β i)) ∧
      (∀ x, x + 24 ≤ P + 24 ∨ P + 24 * (m + 1) ≤ x → σ'.elts x = σ.elts x) ∧
      (σ.ok → σ'.ok) ∧ σ'.facts = σ.facts ∧ σ'.dig = σ.dig ∧ σ'.pool = σ.pool
  | 0, σ, σ', hσ, _, _, h1 => by
    subst hσ
    refine ⟨fun i hi => ?_, fun _ _ => rfl, id, rfl, rfl, rfl⟩
    rw [Nat.le_zero.mp hi]
    exact h1
  | m + 1, σ, σ', hσ, hm, hb, h1 => by
    obtain ⟨e0, x0, o0, f0, d0, p0⟩ := pow_val hsv P B β hP hB m σ _ rfl (by omega) hb h1
    have hL : powL P B (m + 1) = powL P B m ++ [.op .mul (P + 24 * (m + 1)) (P + 24 * m) B] := by
      simp [powL, List.range_succ, List.flatMap_append]
    rw [hL, runS_append] at hσ
    repeat rw [runS_flat hsv _ _ _ rfl] at hσ
    simp only [runS_nil] at hσ
    generalize runS sv (powL P B m) σ = σ0 at hσ e0 x0 o0 f0 d0 p0
    have am : σ0.elts (P + 24 * m) = some (ringPow β m) := e0 m (Nat.le_refl m)
    have bm : σ0.elts B = some β := by rw [x0 B (by omega)]; exact hb
    obtain ⟨e1, x1, o1, f1, d1, p1⟩ := op_put E I .mul (P + 24 * (m + 1)) (P + 24 * m) B σ0
    rw [hσ] at e1 x1 o1 f1 d1 p1
    simp only [FOp.val, VSt.val_of _ am, VSt.val_of _ bm] at e1
    refine ⟨fun i hi => ?_, fun x hx => ?_, fun h => ?_, by rw [f1, f0], by rw [d1, d0], by rw [p1, p0]⟩
    · rcases Nat.lt_or_ge i (m + 1) with hi' | hi'
      · rw [x1 _ (by omega)]
        exact e0 i (by omega)
      · rw [show i = m + 1 by omega, e1, LawfulCommRing.mul_comm]
        rfl
    · rw [x1 _ (by omega)]
      exact x0 x (by omega)
    · exact o1.mpr ⟨o0 h, by unfold Room; omega, VSt.has_of _ am, VSt.has_of _ bm, (by intro e; cases e),
        Or.inr (by unfold SepN; omega), Or.inr (by unfold SepN; omega)⟩

/-- The modulus `X^64 + X^4 + X^3 + X + 1` of `GF2_64`, at `β`. -/
def m64Val (β : Ext) : Ext :=
  CommRingOps.add (CommRingOps.add (CommRingOps.add (CommRingOps.add (ringPow β 64) (ringPow β 4)) (ringPow β 3)) (ringPow β 1))
    CommRingOps.one

theorem modN_m64 : Dsig.LastProof.modN Dsig.BinField.GF64.m64 = [1, 1, 0, 1, 1] ++ List.replicate 59 0 ++ [1] := by decide

theorem m64E_eq (β : Ext) : Dsig.LastProof.m64E β = m64Val β := by
  unfold Dsig.LastProof.m64E m64Val
  rw [modN_m64, Dsig.LastProof.evN_append, Dsig.LastProof.evN_append, Dsig.LastProof.evN_replicate_zero]
  have h4 : ringPow β 4 = CommRingOps.mul β (CommRingOps.mul β (CommRingOps.mul β (CommRingOps.mul β CommRingOps.one))) := rfl
  have h3 : ringPow β 3 = CommRingOps.mul β (CommRingOps.mul β (CommRingOps.mul β CommRingOps.one)) := rfl
  have h1 : ringPow β 1 = CommRingOps.mul β CommRingOps.one := rfl
  have h64 : ringPow β ([1, 1, 0, 1, 1] ++ List.replicate 59 0).length = ringPow β 64 := rfl
  have h5 : ringPow β ([1, 1, 0, 1, 1] : List Nat).length =
      CommRingOps.mul β (CommRingOps.mul β (CommRingOps.mul β (CommRingOps.mul β (CommRingOps.mul β CommRingOps.one)))) := rfl
  rw [h64, h5, h4, h3, h1]
  simp only [Dsig.Crypto.DovetailBitLift.evN_cons, Dsig.Crypto.DovetailBitLift.evN_nil, natToRing]
  generalize ringPow β 64 = X
  field_alg

/-! ## Helpers of the code -/

theorem makes_fMulNew (m : Bool) (N a b : Nat) (h : N ≠ b) : Makes m (fMulNew a b) N N [.op .mul N a b] 1 :=
  makes_congr (makes_bind (N + 24) (makes_room m N 1) (by omega) (makes_bind0 (makes_mulTo m _ _ _ _ h) (makes_pure m _ N))) rfl rfl

theorem makes_fAddNew (m : Bool) (N a b : Nat) : Makes m (fAddNew a b) N N [.op .add N a b] 1 :=
  makes_congr (makes_bind (N + 24) (makes_room m N 1) (by omega) (makes_bind0 (makes_put m _ _) (makes_pure m _ N))) rfl rfl

theorem makes_fSubNew (m : Bool) (N a b : Nat) : Makes m (fSubNew a b) N N [.op .sub N a b] 1 :=
  makes_congr (makes_bind (N + 24) (makes_room m N 1) (by omega) (makes_bind0 (makes_put m _ _) (makes_pure m _ N))) rfl rfl

theorem makes_comb3New (m : Bool) (N b128 b256 x0 x1 x2 : Nat) :
    Makes m (comb3New b128 b256 x0 x1 x2) N N [.copy N x0, .op .mulAdd N b128 x1, .op .mulAdd N b256 x2] 1 :=
  makes_congr (makes_bind (N + 24) (makes_room m N 1) (by omega)
    (makes_bind0 (makes_put m _ _) (makes_bind0 (makes_put m _ _) (makes_bind0 (makes_put m _ _) (makes_pure m _ N))))) rfl rfl

theorem makes_eqTableNew (m : Bool) (N x count : Nat) : Makes m (eqTableNew x count) N N [.eqTable N x count] (2 ^ count) :=
  makes_congr (makes_bind (N + 24 * 2 ^ count) (makes_room m N (2 ^ count)) rfl (makes_bind0 (makes_put m _ _) (makes_pure m _ N)))
    rfl (Nat.add_zero _)

theorem word_put (E : Env) (I : Bytes) (d a powers : Nat) (σ : VSt) : PutLike σ (Step.val1 E I (.word d a powers) σ)
    (Room d 24 ∧ input ≤ a ∧ a + 8 ≤ 2 ^ 64 ∧ ∀ j, j < 64 → σ.has (powers + 24 * j)) d
    (sumTo (fun j => if (SolanaLift.Asm.get64 I (adr a)).toNat.testBit j then σ.val (powers + 24 * j) else CommRingOps.zero) 64) :=
  putLike _ _ _ _

/-- `.eqTable` over the values: the table `eq(x, ·)` at `t`. -/
theorem eqTable_val (E : Env) (I : Bytes) (t x count : Nat) (σ : VSt) :
    (∀ i, i < 2 ^ count → (Step.val1 E I (.eqTable t x count) σ).elts (t + 24 * i) =
      some (eqTab ((List.range count).map fun j => σ.val (x + 24 * j)) i)) ∧
    (∀ y, y + 24 ≤ t ∨ t + 24 * 2 ^ count ≤ y → (Step.val1 E I (.eqTable t x count) σ).elts y = σ.elts y) ∧
    ((Step.val1 E I (.eqTable t x count) σ).ok ↔ σ.ok ∧ (Room t (24 * 2 ^ count) ∧ 1 ≤ count ∧ count < 32 ∧
      (t + 24 * 2 ^ count ≤ x ∨ x + 24 * count ≤ t) ∧ ∀ j, j < count → σ.has (x + 24 * j))) ∧
    (Step.val1 E I (.eqTable t x count) σ).facts = σ.facts ∧ (Step.val1 E I (.eqTable t x count) σ).dig = σ.dig ∧
    (Step.val1 E I (.eqTable t x count) σ).pool = σ.pool := by
  refine ⟨fun i hi => ?_, fun y hy => ?_, Iff.rfl, rfl, rfl, rfl⟩
  · simp only [Step.val1, VSt.putMany]
    rw [if_pos ⟨by omega, by omega, by omega⟩, show (t + 24 * i - t) / 24 = i by omega]
  · simp only [Step.val1, VSt.putMany]
    rw [if_neg (by omega), if_pos hy]
    rfl

end RowsSpec

open RowsSpec

/-! ## The rows' check: the code -/

/-- Where the rows' check is in the input, and where its twenty values are. -/
def rowsAddr (p : Plan) : Nat := proofAt + p.rowsAt
def rowsEnd (p : Plan) : Nat := proofAt + p.rowsAt + 96 * p.k
/-- The rooms the section takes: `ξ`, `ρ`, the powers of `β`, four more, `r`, and seventeen for the row's form. -/
def rowsRooms (p : Plan) : Nat := 2 * p.k + 89
/-- The rooms of the powers of `β`, of `r` and of the form. -/
def rowsPowers (p : Plan) (N : Nat) : Nat := N + 96 + 24 * p.k
def rowsR (p : Plan) (N : Nat) : Nat := rowsPowers p N + 1632
def rowsF (p : Plan) (N : Nat) : Nat := rowsR p N + 24 * p.k

/-- The section of `mainG` from the point of the public rows to the check of the row's form: it returns the rooms of `ξ`, of the powers
of `β`, of `β^64`, `β^128`, `β^256`, and of `r`. -/
def rowsG (p : Plan) (s : Begun) (pr claim : Nat) : Gen (Nat × Nat × Nat × Nat × Nat × Nat) := do
  let k := p.k
  let one := s.one
  let beta := s.beta
  -- The point of the public rows, and that of the rows' check.
  let xi ← room 4
  challengeTo xi
  for i in [1:4] do drawTo (xi + 24 * i)
  let rho ← room k
  for i in [0:k] do drawTo (rho + 24 * i)
  -- The powers of `β` below the 64th, and the 64th, 128th and 256th; the modulus `X^64 + X^4 + X^3 + X + 1` at `β`.
  let powers ← room 64
  copyTo powers one
  for i in [1:64] do mulTo (powers + 24 * i) (powers + 24 * (i - 1)) beta
  let power (i : Nat) : Nat := powers + 24 * i
  let b64 ← fMulNew (power 63) beta
  let b128 ← fMulNew b64 b64
  let b256 ← fMulNew b128 b128
  let modulus ← fAddNew b64 (power 4)
  addTo modulus modulus (power 3)
  addTo modulus modulus (power 1)
  addTo modulus modulus one
  -- The rows.
  copyTo claim s.naught
  let r ← room k
  let rows := pr + p.rowsAt
  canonical rows (4 * k + Plan.rowValues)
  roundsG fRound4 rows k 4 claim r
  let ends := rows + 96 * k
  take ends (24 * Plan.rowValues)
  let rd (t i : Nat) : Nat := ends + 24 * (3 * t + i)
  let v := ends + 24 * 12
  let q := ends + 24 * 13
  let h := ends + 24 * 14
  let kap := ends + 24 * 15
  let sv := ends + 24 * 16
  let cp := ends + 24 * 17
  let cm := ends + 24 * 18
  let raw := ends + 24 * 19
  let form ← room 1
  -- The product: `a_0 (b_0, b_1, b_2) + a_1 (b_2, b_0 + b_2, b_1) + a_2 (b_1, b_1 + b_2, b_0 + b_2)`.
  let b02 ← fAddNew (rd 1 0) (rd 1 2)
  let b12 ← fAddNew (rd 1 1) (rd 1 2)
  mulTo form (rd 0 0) (← comb3New b128 b256 (rd 1 0) (rd 1 1) (rd 1 2))
  mulAddTo form (rd 0 1) (← comb3New b128 b256 (rd 1 2) b02 (rd 1 1))
  mulAddTo form (rd 0 2) (← comb3New b128 b256 (rd 1 1) b12 b02)
  mulAddTo form modulus q
  addTo form form kap
  -- What is added to it: two values, or three words side by side, or two words.
  let added (i : Nat) : Gen Nat := fAddNew (rd 2 i) (rd 3 i)
  let words ← added 0
  let both ← comb3New b128 b256 words (← added 1) (← added 2)
  let plain ← fSubNew one cp
  subTo plain plain cm
  mulAddTo form plain both
  mulAddTo form cp (← comb3New b128 b256 (rd 1 0) (rd 2 0) (rd 3 0))
  mulAddTo form cm words
  subTo form form (← fMulNew sv v)
  subTo form form h
  mulTo form form (← fSubNew one raw)
  mulTo form form (← eqOf one rho r k)
  same form claim
  return (xi, powers, b64, b128, b256, r)

/-- The steps of the coins: `ξ` and `ρ`. -/
def rowsCoinsL (N k : Nat) : List Step := [.challenge N] ++ drawsL (N + 24) 3 ++ drawsL (N + 96) k

/-- `β^64, β^128, β^256` and the modulus at `β`, from the powers at `P`. -/
def tailL (P B O : Nat) : List Step :=
  [.op .mul (P + 1536) (P + 24 * 63) B, .op .mul (P + 1560) (P + 1536) (P + 1536), .op .mul (P + 1584) (P + 1560) (P + 1560),
    .op .add (P + 1608) (P + 1536) (P + 24 * 4), .op .add (P + 1608) (P + 1608) (P + 24 * 3), .op .add (P + 1608) (P + 1608) (P + 24 * 1),
    .op .add (P + 1608) (P + 1608) O]

/-- The steps of the powers of `β`. -/
def rowsPowsL (P B O : Nat) : List Step := [.copy P O] ++ powL P B 63 ++ tailL P B O

/-- The steps of the rows' rounds, from the claim zero, and of the twenty values taken in. -/
def rowsRoundsL (p : Plan) (pr Z C R : Nat) : List Step :=
  [.copy C Z, .canon (pr + p.rowsAt) (4 * p.k + Plan.rowValues)] ++ roundsL fRound4 (pr + p.rowsAt) p.k 4 C R ++
    [.take (pr + p.rowsAt + 96 * p.k) (24 * Plan.rowValues)]

/-- The straight steps of the row's form, at `F`, from the twenty values at `e`. -/
def rowsFormL (O M B128 B256 e F : Nat) : List Step :=
  let rd (t i : Nat) : Nat := e + 24 * (3 * t + i)
  [.op .add (F + 24) (rd 1 0) (rd 1 2), .op .add (F + 48) (rd 1 1) (rd 1 2),
    .copy (F + 72) (rd 1 0), .op .mulAdd (F + 72) B128 (rd 1 1), .op .mulAdd (F + 72) B256 (rd 1 2), .op .mul F (rd 0 0) (F + 72),
    .copy (F + 96) (rd 1 2), .op .mulAdd (F + 96) B128 (F + 24), .op .mulAdd (F + 96) B256 (rd 1 1), .op .mulAdd F (rd 0 1) (F + 96),
    .copy (F + 120) (rd 1 1), .op .mulAdd (F + 120) B128 (F + 48), .op .mulAdd (F + 120) B256 (F + 24), .op .mulAdd F (rd 0 2) (F + 120),
    .op .mulAdd F M (e + 24 * 13), .op .add F F (e + 24 * 15),
    .op .add (F + 144) (rd 2 0) (rd 3 0), .op .add (F + 168) (rd 2 1) (rd 3 1), .op .add (F + 192) (rd 2 2) (rd 3 2),
    .copy (F + 216) (F + 144), .op .mulAdd (F + 216) B128 (F + 168), .op .mulAdd (F + 216) B256 (F + 192),
    .op .sub (F + 240) O (e + 24 * 17), .op .sub (F + 240) (F + 240) (e + 24 * 18), .op .mulAdd F (F + 240) (F + 216),
    .copy (F + 264) (rd 1 0), .op .mulAdd (F + 264) B128 (rd 2 0), .op .mulAdd (F + 264) B256 (rd 3 0),
    .op .mulAdd F (e + 24 * 17) (F + 264), .op .mulAdd F (e + 24 * 18) (F + 144),
    .op .mul (F + 288) (e + 24 * 16) (e + 24 * 12), .op .sub F F (F + 288), .op .sub F F (e + 24 * 14),
    .op .sub (F + 312) O (e + 24 * 19), .op .mul F F (F + 312)]

/-- The steps of the check: the form, `eq(ρ, r)`, their product against the claim. -/
def rowsCheckL (O X R M B128 B256 e F C k : Nat) : List Step :=
  rowsFormL O M B128 B256 e F ++ eqOfL O X R k (F + 336) ++ [.op .mul F F (F + 336), .same F C]

/-- The steps `rowsG` makes. -/
def rowsL (p : Plan) (s : Begun) (pr claim N : Nat) : List Step :=
  rowsCoinsL N p.k ++ rowsPowsL (rowsPowers p N) s.beta s.one ++ rowsRoundsL p pr s.naught claim (rowsR p N) ++
    rowsCheckL s.one (N + 96) (rowsR p N) (rowsPowers p N + 1608) (rowsPowers p N + 1560) (rowsPowers p N + 1584)
      (pr + p.rowsAt + 96 * p.k) (rowsF p N) claim p.k

theorem rowsG_makes (m : Bool) (p : Plan) (s : Begun) (pr claim N : Nat) (hb : s.beta + 24 ≤ N)
    (hpr : N + 24 * rowsRooms p ≤ pr) :
    Makes m (rowsG p s pr claim) N (N, rowsPowers p N, rowsPowers p N + 1536, rowsPowers p N + 1560, rowsPowers p N + 1584, rowsR p N)
      (rowsL p s pr claim N) (rowsRooms p) := by
  unfold rowsG
  have hP : rowsPowers p N = N + 96 + 24 * p.k := rfl
  have hR : rowsR p N = rowsPowers p N + 1632 := rfl
  have hF : rowsF p N = rowsR p N + 24 * p.k := rfl
  have hRo : rowsRooms p = 2 * p.k + 89 := rfl
  refine makes_congr (
    makes_bind (N + 96) (makes_room m N 4) (by omega) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_forIn_range0 m 1 4 _ (N + 96) (fun j => [.next, .challenge (N + 24 + 24 * j)]) (fun j _ =>
      makes_congr (makes_bind0 (makes_drawTo m _ _) (makes_pure m _ _))
        (by rw [List.append_nil, show N + 24 * (1 + j) = N + 24 + 24 * j by omega]) rfl)) <|
    makes_bind (rowsPowers p N) (makes_room m (N + 96) p.k) (by omega) <|
    makes_bind0 (makes_forIn_range0 m 0 p.k _ (rowsPowers p N) (fun j => [.next, .challenge (N + 96 + 24 * (0 + j))])
      (fun j _ => makes_bind0 (makes_drawTo m _ _) (makes_pure m _ _))) <|
    makes_bind (rowsPowers p N + 1536) (makes_room m (rowsPowers p N) 64) (by omega) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_forIn_range0 m 1 64 _ (rowsPowers p N + 1536)
      (fun j => [.op .mul (rowsPowers p N + 24 * (j + 1)) (rowsPowers p N + 24 * j) s.beta]) (fun j _ =>
        makes_congr (makes_bind0 (makes_mulTo m _ _ _ _ (by omega)) (makes_pure m _ _))
          (by rw [List.append_nil, Nat.add_sub_cancel_left, Nat.add_comm 1 j]) rfl)) <|
    makes_bind (rowsPowers p N + 1560) (makes_fMulNew m _ _ _ (by omega)) (by omega) <|
    makes_bind (rowsPowers p N + 1584) (makes_fMulNew m _ _ _ (by omega)) (by omega) <|
    makes_bind (rowsPowers p N + 1608) (makes_fMulNew m _ _ _ (by omega)) (by omega) <|
    makes_bind (rowsR p N) (makes_fAddNew m _ _ _) (by omega) <|
    makes_bind0 (makes_put m _ _) <| makes_bind0 (makes_put m _ _) <| makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (rowsF p N) (makes_room m (rowsR p N) p.k) (by omega) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_roundsG m _ _ _ _ _ _ _) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (rowsF p N + 24) (makes_room m (rowsF p N) 1) (by omega) <|
    makes_bind (rowsF p N + 48) (makes_fAddNew m _ _ _) (by omega) <|
    makes_bind (rowsF p N + 72) (makes_fAddNew m _ _ _) (by omega) <|
    makes_bind (rowsF p N + 96) (makes_comb3New m _ _ _ _ _ _) (by omega) <|
    makes_bind0 (makes_mulTo m _ _ _ _ (by omega)) <|
    makes_bind (rowsF p N + 120) (makes_comb3New m _ _ _ _ _ _) (by omega) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (rowsF p N + 144) (makes_comb3New m _ _ _ _ _ _) (by omega) <|
    makes_bind0 (makes_put m _ _) <| makes_bind0 (makes_put m _ _) <| makes_bind0 (makes_put m _ _) <|
    makes_bind (rowsF p N + 168) (makes_fAddNew m _ _ _) (by omega) <|
    makes_bind (rowsF p N + 192) (makes_fAddNew m _ _ _) (by omega) <|
    makes_bind (rowsF p N + 216) (makes_fAddNew m _ _ _) (by omega) <|
    makes_bind (rowsF p N + 240) (makes_comb3New m _ _ _ _ _ _) (by omega) <|
    makes_bind (rowsF p N + 264) (makes_fSubNew m _ _ _) (by omega) <|
    makes_bind0 (makes_put m _ _) <| makes_bind0 (makes_put m _ _) <|
    makes_bind (rowsF p N + 288) (makes_comb3New m _ _ _ _ _ _) (by omega) <|
    makes_bind0 (makes_put m _ _) <| makes_bind0 (makes_put m _ _) <|
    makes_bind (rowsF p N + 312) (makes_fMulNew m _ _ _ (by unfold Plan.rowsAt at *; omega)) (by omega) <|
    makes_bind0 (makes_put m _ _) <| makes_bind0 (makes_put m _ _) <|
    makes_bind (rowsF p N + 336) (makes_fSubNew m _ _ _) (by omega) <|
    makes_bind0 (makes_mulTo m _ _ _ _ (by omega)) <|
    makes_bind (rowsF p N + 408) (makes_eqOf m _ _ _ _ _ (fun i hi => by omega)) (by omega) <|
    makes_bind0 (makes_mulTo m _ _ _ _ (by omega)) <|
    makes_bind0 (makes_put m _ _) (makes_pure m _ _)) ?_ ?_
  · simp only [rowsL, rowsCoinsL, rowsPowsL, rowsRoundsL, rowsCheckL, rowsFormL, tailL, drawsL, powL, Nat.zero_add, Nat.sub_zero,
      Nat.reduceSub, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.singleton_append]
  · omega

/-! ## The coins, and what the proof sends -/

/-- `ξ`: the first coordinate from the digest as it is, the three others drawn. -/
def xiC (dig : List UInt8) (i : Nat) : Ext := coinOf (shaN i dig)
def coinsXi (dig : List UInt8) : List Ext := (List.range 4).map (xiC dig)
/-- `ρ`: drawn after `ξ`. -/
def rhoC (dig : List UInt8) (i : Nat) : Ext := coinOf (shaN (i + 1) (shaN 3 dig))
def coinsRho (p : Plan) (dig : List UInt8) : List Ext := (List.range p.k).map (rhoC dig)
/-- The transcript after `i` of the rows' rounds, and their challenges `r`. -/
def digRowsR (p : Plan) (I : Bytes) (dig : List UInt8) (i : Nat) : List UInt8 := rDig I (rowsAddr p) 4 (shaN p.k (shaN 3 dig)) i
def rowsRC (p : Plan) (I : Bytes) (dig : List UInt8) (i : Nat) : Ext := coinOf (digRowsR p I dig (i + 1))
def coinsRows (p : Plan) (I : Bytes) (dig : List UInt8) : List Ext := (List.range p.k).map (rowsRC p I dig)
/-- The transcript after the section: after the rounds, the twenty values. -/
def digRows (p : Plan) (I : Bytes) (dig : List UInt8) : List UInt8 :=
  sha (digRowsR p I dig p.k ++ SolanaLift.Asm.bytesAt I (adr (rowsEnd p)) 480)

/-- Coefficient `j` of round `i` the proof sends: `c0, c2, c3, c4`. -/
def rowsCoef (p : Plan) (I : Bytes) (i j : Nat) : Ext := elt I (rowsAddr p + 24 * 4 * i + 24 * j)
/-- The rows' round polynomials (`SentH.rows`). -/
def sentRows (p : Plan) (I : Bytes) : List Ext → UniPoly Ext := sentPoly (rowsCoef p I) 4 CommRingOps.zero
/-- The twenty values (`SentH.rd`, `v`, `q`, `h`, `kap`, `sv`, `cp`, `cm`, `raw`). -/
def rowVal (p : Plan) (I : Bytes) (j : Nat) : Ext := elt I (rowsEnd p + 24 * j)
def rdRows (p : Plan) (I : Bytes) (t i : Nat) : Ext := rowVal p I (3 * t + i)
def vRows (p : Plan) (I : Bytes) : Ext := rowVal p I 12
def qRows (p : Plan) (I : Bytes) : Ext := rowVal p I 13
def hRows (p : Plan) (I : Bytes) : Ext := rowVal p I 14
def kapRows (p : Plan) (I : Bytes) : Ext := rowVal p I 15
def svRows (p : Plan) (I : Bytes) : Ext := rowVal p I 16
def cpRows (p : Plan) (I : Bytes) : Ext := rowVal p I 17
def cmRows (p : Plan) (I : Bytes) : Ext := rowVal p I 18
def rawRows (p : Plan) (I : Bytes) : Ext := rowVal p I 19
/-- The claim the rounds end on. -/
def claimRows (p : Plan) (I : Bytes) (dig : List UInt8) : Ext := claimsN (rowsCoef p I) (rowsRC p I dig) 4 CommRingOps.zero p.k

/-! ## The rows' check over the values, piece by piece -/

theorem coins_val {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (k N : Nat) (dig : List UInt8)
    (σ σ' : VSt) (hσ : runS sv (rowsCoinsL N k) σ = σ') (hd : σ.dig = dig) (hN : heap + 128 ≤ N) (hR : N + 96 + 24 * k ≤ input) :
    σ'.dig = shaN k (shaN 3 dig) ∧ σ'.pool = σ.pool ∧ σ'.facts = σ.facts ∧ (σ.ok → σ'.ok) ∧
      (∀ i, i < 4 → σ'.elts (N + 24 * i) = some (xiC dig i)) ∧ (∀ i, i < k → σ'.elts (N + 96 + 24 * i) = some (rhoC dig i)) ∧
      (∀ x, x + 24 ≤ N ∨ N + 96 + 24 * k ≤ x → σ'.elts x = σ.elts x) := by
  unfold rowsCoinsL at hσ
  rw [runS_append, runS_append, runS_flat hsv _ _ _ rfl, runS_nil] at hσ
  obtain ⟨a0, x0, o0, f0, d0, p0⟩ := challenge_put E I N σ
  generalize Step.val1 E I (.challenge N) σ = σ1 at hσ a0 x0 o0 f0 d0 p0
  obtain ⟨d1, p1, f1, o1, e1, x1⟩ := draws_val hsv (N + 24) 3 σ1 _ rfl (by unfold Room; omega)
  generalize runS sv (drawsL (N + 24) 3) σ1 = σ2 at hσ d1 p1 f1 o1 e1 x1
  obtain ⟨d2, p2, f2, o2, e2, x2⟩ := draws_val hsv (N + 96) k σ2 _ hσ (by unfold Room; omega)
  refine ⟨by rw [d2, d1, d0, hd], by rw [p2, p1, p0], by rw [f2, f1, f0], fun h => o2 (o1 (o0.mpr ⟨h, by unfold Room; omega⟩)),
    fun i hi => ?_, fun i hi => ?_, fun x hx => ?_⟩
  · rw [x2 _ (by omega)]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [x1 _ (by omega), Nat.mul_zero, Nat.add_zero, a0, hd]
      rfl
    · have := e1 (i - 1) (by omega)
      rw [show N + 24 + 24 * (i - 1) = N + 24 * i by omega, d0, hd, show i - 1 + 1 = i by omega] at this
      exact this
  · rw [e2 i hi, d1, d0, hd]
    rfl
  · rw [x2 _ (by omega), x1 _ (by omega), x0 _ (by omega)]

/-- The decisions of addresses that the straight code's values need, as rewrites. -/
theorem ne_false_of {a b : Nat} (h : a ≠ b) : (a = b) = False := eq_false h

theorem pows_val {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (P B O : Nat) (β : Ext) (σ σ' : VSt)
    (hσ : runS sv (rowsPowsL P B O) σ = σ') (hP : RoomA P) (hPi : P + 1632 ≤ input) (hB : RoomA B) (hBP : B + 24 ≤ P)
    (hO : RoomA O) (hOP : O + 24 ≤ P) (vB : σ.elts B = some β) (vone : σ.elts O = some (natToRing 1)) :
    (∀ i, i < 64 → σ'.elts (P + 24 * i) = some (ringPow β i)) ∧ σ'.elts (P + 1536) = some (ringPow β 64) ∧
    σ'.elts (P + 1560) = some (ringPow β 128) ∧ σ'.elts (P + 1584) = some (ringPow β 256) ∧
    σ'.elts (P + 1608) = some (m64Val β) ∧ (∀ x, x + 24 ≤ P ∨ P + 1632 ≤ x → σ'.elts x = σ.elts x) ∧
    (σ.ok → σ'.ok) ∧ σ'.facts = σ.facts ∧ σ'.dig = σ.dig ∧ σ'.pool = σ.pool := by
  have hhe := heap_eq
  have hie := input_eq
  unfold rowsPowsL at hσ
  rw [runS_append, runS_append, runS_flat hsv _ _ _ rfl, runS_nil] at hσ
  obtain ⟨a0, x0, o0, f0, d0, p0⟩ := copy_put E I P O σ
  generalize Step.val1 E I (.copy P O) σ = σ1 at hσ a0 x0 o0 f0 d0 p0
  rw [VSt.val_of _ vone, natToRing_one] at a0
  unfold RoomA at hP hB hO
  have vB1 : σ1.elts B = some β := by rw [x0 B (by omega)]; exact vB
  obtain ⟨e2, x2, o2, f2, d2, p2⟩ := pow_val hsv P B β (by omega) hBP 63 σ1 _ rfl (by omega) vB1 a0
  generalize runS sv (powL P B 63) σ1 = σ2 at hσ e2 x2 o2 f2 d2 p2
  have vB2 : σ2.elts B = some β := by rw [x2 B (by omega)]; exact vB1
  have vO2 : σ2.elts O = some (natToRing 1) := by rw [x2 O (by omega), x0 O (by omega)]; exact vone
  have hs : Shape (P + 1536) (P + 1632) (tailL P B O) := by
    simp only [Shape, tailL, RowsSpec.RoomA, RowsSpec.Tracked, reduceCtorEq, or_self, imp_false, implies_true, and_true, true_or, or_true, eq_self_iff_true]
    repeat' apply And.intro
    all_goals first | trivial | omega
  obtain ⟨sat, sfar, sok, sfa, sdi, spo⟩ := straight_val hsv (P + 1536) (P + 1632) _ σ2 σ2.elts hs (fun _ _ => rfl)
  rw [hσ] at sat sfar sok sfa sdi spo
  have h63 := e2 63 (by omega)
  have h4 := e2 4 (by omega)
  have h3 := e2 3 (by omega)
  have h1 := e2 1 (by omega)
  simp only [Nat.reduceMul] at h63 h4 h3 h1
  have dB : ∀ c, (B = P + c) = False := fun c => ne_false_of (by omega)
  have dO : ∀ c, (O = P + c) = False := fun c => ne_false_of (by omega)
  have m64 : CommRingOps.mul (ringPow β 63) β = ringPow β 64 := LawfulCommRing.mul_comm _ _
  have m128 : CommRingOps.mul (ringPow β 64) (ringPow β 64) = ringPow β 128 := (Dsig.LastProof.ringPow_add β 64 64).symm
  have m256 : CommRingOps.mul (ringPow β 128) (ringPow β 128) = ringPow β 256 := (Dsig.LastProof.ringPow_add β 128 128).symm
  have v64 : evalL (tailL P B O) σ2.elts (P + 1536) = some (ringPow β 64) := by
    simp (config := { decide := true }) only [Nat.add_left_cancel_iff, tailL, evalL, updO, vO, FOp.val, Option.getD_some, ↓reduceIte, eq_self_iff_true, h63, h4, h3, h1, vB2, vO2, dB, dO,
      Nat.reduceMul, m64, m128, m256]
  have v128 : evalL (tailL P B O) σ2.elts (P + 1560) = some (ringPow β 128) := by
    simp (config := { decide := true }) only [Nat.add_left_cancel_iff, tailL, evalL, updO, vO, FOp.val, Option.getD_some, ↓reduceIte, eq_self_iff_true, h63, h4, h3, h1, vB2, vO2, dB, dO,
      Nat.reduceMul, m64, m128, m256]
  have v256 : evalL (tailL P B O) σ2.elts (P + 1584) = some (ringPow β 256) := by
    simp (config := { decide := true }) only [Nat.add_left_cancel_iff, tailL, evalL, updO, vO, FOp.val, Option.getD_some, ↓reduceIte, eq_self_iff_true, h63, h4, h3, h1, vB2, vO2, dB, dO,
      Nat.reduceMul, m64, m128, m256]
  have vm : evalL (tailL P B O) σ2.elts (P + 1608) = some (m64Val β) := by
    simp (config := { decide := true }) only [Nat.add_left_cancel_iff, tailL, evalL, updO, vO, FOp.val, Option.getD_some, ↓reduceIte, eq_self_iff_true, h63, h4, h3, h1, vB2, vO2, dB, dO,
      Nat.reduceMul, m64, m128, m256, natToRing_one, m64Val]
  have hk : Known (tailL P B O) σ2.elts := by
    simp (config := { decide := true }) only [Nat.add_left_cancel_iff, true_and, Known, tailL, updO, vO, FOp.val, Option.getD_some, Option.isSome_some, ↓reduceIte, eq_self_iff_true, h63, h4, h3, h1,
      vB2, vO2, dB, dO, Nat.reduceMul, reduceCtorEq, false_implies, and_self, and_true]
  refine ⟨fun i hi => ?_, by rw [sat _ (Or.inl ⟨by omega, by omega, by omega⟩), v64], by rw [sat _ (Or.inl ⟨by omega, by omega, by omega⟩), v128],
    by rw [sat _ (Or.inl ⟨by omega, by omega, by omega⟩), v256], by rw [sat _ (Or.inl ⟨by omega, by omega, by omega⟩), vm],
    fun x hx => ?_, fun h => sok (o2 (o0.mpr ⟨h, ⟨by omega, by omega⟩, VSt.has_of _ vone, Or.inr (by unfold SepN; omega)⟩)) hk,
    by rw [sfa, f2, f0], by rw [sdi, d2, d0], by rw [spo, p2, p0]⟩
  · rw [sfar _ (by omega)]
    exact e2 i (by omega)
  · rw [sfar _ (by omega), x2 _ (by omega), x0 _ (by omega)]

set_option maxRecDepth 8000 in
theorem rounds_part {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (p : Plan) (Z C R : Nat) (d0 : List UInt8)
    (σ σ' : VSt) (hσ : runS sv (rowsRoundsL p proofAt Z C R) σ = σ') (hd : σ.dig = d0) (vZ : σ.elts Z = some (natToRing 0))
    (hC : RoomA C) (hZ : RoomA Z) (hZC : Z ≠ C) (hR : heap + 128 ≤ R) (hRi : R + 24 * p.k ≤ input) (hCR : C + 24 ≤ R)
    (hfit : rowsAddr p + 24 * (4 * p.k + 20) ≤ 2 ^ 64) :
    σ'.dig = sha (rDig I (rowsAddr p) 4 d0 p.k ++ SolanaLift.Asm.bytesAt I (adr (rowsEnd p)) 480) ∧ σ'.pool = σ.pool ∧
    σ'.facts = σ.facts ∧ (σ.ok → σ'.ok) ∧
    (∀ i, i < p.k → σ'.elts (R + 24 * i) = some (coinOf (rDig I (rowsAddr p) 4 d0 (i + 1)))) ∧
    σ'.elts C = some (claimsN (rowsCoef p I) (fun i => coinOf (rDig I (rowsAddr p) 4 d0 (i + 1))) 4 CommRingOps.zero p.k) ∧
    (∀ j, j < 4 * p.k + 20 → σ'.elts (rowsAddr p + 24 * j) = some (elt I (rowsAddr p + 24 * j))) ∧
    (∀ x, (x + 24 ≤ C ∨ C + 24 ≤ x) → (x + 24 ≤ R ∨ R + 24 * p.k ≤ x) →
      (x < rowsAddr p ∨ rowsAddr p + 24 * (4 * p.k + 20) ≤ x) → σ'.elts x = σ.elts x) := by
  have hhe := heap_eq
  have hie := input_eq
  have hpr : proofAt = input + 160 + 312 := rfl
  have hA : rowsAddr p = proofAt + p.rowsAt := rfl
  have hE : rowsEnd p = rowsAddr p + 96 * p.k := rfl
  have hRV : Plan.rowValues = 20 := rfl
  rw [two_pow_64] at hfit
  unfold RoomA at hC hZ
  unfold rowsRoundsL at hσ
  rw [hRV, ← hA, show rowsAddr p + 96 * p.k = rowsEnd p from rfl] at hσ
  rw [runS_append, runS_append] at hσ
  repeat rw [runS_flat hsv _ _ _ rfl] at hσ
  simp only [runS_nil] at hσ
  obtain ⟨aC, xC, oC, fC, dC, pC⟩ := copy_put E I C Z σ
  generalize Step.val1 E I (.copy C Z) σ = σC at hσ aC xC oC fC dC pC
  rw [VSt.val_of _ vZ] at aC
  generalize hK : Step.val1 E I (.canon (rowsAddr p) (4 * p.k + 20)) σC = σK at hσ
  have eK : σK.elts = (σC.known I (rowsAddr p) (4 * p.k + 20)).elts := by rw [← hK]; rfl
  have pK : σK.pool = σC.pool := by rw [← hK]; rfl
  have dK : σK.dig = σC.dig := by rw [← hK]; rfl
  have oK : σK.ok ↔ σC.ok ∧ (input ≤ rowsAddr p ∧ 1 ≤ 4 * p.k + 20 ∧ 4 * p.k + 20 < 2 ^ 32 ∧
      rowsAddr p + 24 * (4 * p.k + 20) ≤ 2 ^ 64) := by rw [← hK]; exact Iff.rfl
  have fK : σK.facts = σC.facts := by rw [← hK]; rfl
  have sentK : ∀ j, j < 4 * p.k + 20 → σK.elts (rowsAddr p + 24 * j) = some (elt I (rowsAddr p + 24 * j)) := fun j hj => by
    rw [eK, VSt.known_in _ _ _ _ _ (by omega) (by omega) (by omega)]
  have claimK : σK.elts C = some (natToRing 0) := by
    rw [eK, VSt.known_out _ _ _ _ _ (by omega)]
    exact aC
  have hcsK : ∀ i, i < p.k → ∀ j, j < 4 → σK.elts (rowsAddr p + 24 * 4 * i + 24 * j) = some (rowsCoef p I i j) :=
    fun i hi j hj => by
      have := sentK (4 * i + j) (by omega)
      rw [show rowsAddr p + 24 * (4 * i + j) = rowsAddr p + 24 * 4 * i + 24 * j by omega] at this
      exact this
  obtain ⟨dR, pR, fR, oR, zR, cR, xR⟩ := rounds_val hsv fRound4 (rowsAddr p) 4 C R (rowsCoef p I) (by omega) (by omega) (by omega)
    (by unfold Room; omega) p.k σK _ (natToRing 0) rfl (by rw [two_pow_64]; omega) (by unfold Room; omega) (by omega) hcsK claimK
  generalize runS sv (roundsL fRound4 (rowsAddr p) p.k 4 C R) σK = σR at hσ dR pR fR oR zR cR xR
  rw [dK, dC, hd] at dR zR cR
  generalize hT : Step.val1 E I (.take (rowsEnd p) (24 * 20)) σR = σT at hσ
  have eT : σT.elts = σR.elts := by rw [← hT]; rfl
  have pT : σT.pool = σR.pool := by rw [← hT]; rfl
  have dT : σT.dig = sha (σR.dig ++ SolanaLift.Asm.bytesAt I (adr (rowsEnd p)) (24 * 20)) := by rw [← hT]; rfl
  have oT : σT.ok ↔ σR.ok ∧ (input ≤ rowsEnd p ∧ rowsEnd p + 24 * 20 ≤ 2 ^ 64 ∧ 24 * 20 < 2 ^ 32) := by rw [← hT]; exact Iff.rfl
  have fT : σT.facts = σR.facts := by rw [← hT]; rfl
  subst hσ
  refine ⟨by rw [dT, dR], by rw [pT, pR, pK, pC], by rw [fT, fR, fK, fC], fun h => ?_, fun i hi => ?_, ?_, fun j hj => ?_,
    fun x h1 h2 h3 => ?_⟩
  · have sC := oC.mpr ⟨h, ⟨by omega, by omega⟩, VSt.has_of _ vZ, Or.inr (by unfold SepN; omega)⟩
    have k1 : input ≤ rowsAddr p := by omega
    have k3 : 4 * p.k + 20 < 2 ^ 32 := by
      have : (2 : Nat) ^ 32 = 4294967296 := rfl
      omega
    have t1 : input ≤ rowsEnd p := by omega
    have t2 : rowsEnd p + 24 * 20 ≤ 2 ^ 64 := by rw [two_pow_64]; omega
    have t3 : (24 * 20 : Nat) < 2 ^ 32 := by decide
    exact oT.mpr ⟨oR (oK.mpr ⟨sC, k1, by omega, k3, by rw [two_pow_64]; exact hfit⟩), t1, t2, t3⟩
  · rw [eT]; exact zR i hi
  · rw [eT]; exact cR
  · rw [eT, xR _ (by omega) (by omega)]; exact sentK j hj
  · rw [eT, xR _ h1 h2, eK, VSt.known_out _ _ _ _ _ h3, xC _ h1]

/-- The program's form, in its order: the product by `1, β^128, β^256` (`b128`, `b256`), `m q + κ`, what is added, `- sv v - h`, times
`1 - raw`; `o` is the element one. -/
def progForm (o b128 b256 m : Ext) (rv : Nat → Ext) : Ext :=
  let rd (t i : Nat) : Ext := rv (3 * t + i)
  let c3 (x0 x1 x2 : Ext) : Ext := CommRingOps.add (CommRingOps.add x0 (CommRingOps.mul b128 x1)) (CommRingOps.mul b256 x2)
  let b02 := CommRingOps.add (rd 1 0) (rd 1 2)
  let b12 := CommRingOps.add (rd 1 1) (rd 1 2)
  let f1 := CommRingOps.mul (rd 0 0) (c3 (rd 1 0) (rd 1 1) (rd 1 2))
  let f2 := CommRingOps.add f1 (CommRingOps.mul (rd 0 1) (c3 (rd 1 2) b02 (rd 1 1)))
  let f3 := CommRingOps.add f2 (CommRingOps.mul (rd 0 2) (c3 (rd 1 1) b12 b02))
  let f4 := CommRingOps.add f3 (CommRingOps.mul m (rv 13))
  let f5 := CommRingOps.add f4 (rv 15)
  let words := CommRingOps.add (rd 2 0) (rd 3 0)
  let both := c3 words (CommRingOps.add (rd 2 1) (rd 3 1)) (CommRingOps.add (rd 2 2) (rd 3 2))
  let plain := CommRingOps.sub (CommRingOps.sub o (rv 17)) (rv 18)
  let f6 := CommRingOps.add f5 (CommRingOps.mul plain both)
  let f7 := CommRingOps.add f6 (CommRingOps.mul (rv 17) (c3 (rd 1 0) (rd 2 0) (rd 3 0)))
  let f8 := CommRingOps.add f7 (CommRingOps.mul (rv 18) words)
  let f9 := CommRingOps.sub f8 (CommRingOps.mul (rv 16) (rv 12))
  let f10 := CommRingOps.sub f9 (rv 14)
  CommRingOps.mul f10 (CommRingOps.sub o (rv 19))

/-- **The program's form is the row's form**: at `β^128`, `β^256` and the modulus at `β`, times `1 - raw`. -/
theorem progForm_eq (β : Ext) (rv : Nat → Ext) (Q : Ext) :
    CommRingOps.mul (progForm CommRingOps.one (ringPow β 128) (ringPow β 256) (m64Val β) rv) Q =
      CommRingOps.mul Q (CommRingOps.mul (CommRingOps.sub CommRingOps.one (rv 19))
        (Dsig.LastProof.rowForm β (Dsig.LastProof.m64E β) (fun i => rv (3 * 0 + i)) (fun i => rv (3 * 1 + i))
          (fun i => rv (3 * 2 + i)) (fun i => rv (3 * 3 + i)) (rv 13) (rv 15) (rv 16) (rv 17) (rv 18) (rv 12) (rv 14))) := by
  rw [m64E_eq]
  simp only [progForm, Dsig.LastProof.rowForm, Dsig.LastProof.bilE, Dsig.LastProof.comb3, Nat.reduceMul, Nat.reduceAdd,
    Nat.add_zero, Nat.zero_add]
  generalize ringPow β 128 = A
  generalize ringPow β 256 = B
  generalize m64Val β = M
  field_alg

set_option maxHeartbeats 1600000 in
/-- **The check of the row's form, over the values**: the program's form times `eq(ρ, r)`, against the claim. -/
theorem form_val {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv)
    (O X R M B128 B256 e F C k : Nat) (o b128 b256 mv : Ext) (rv av bv : Nat → Ext) (cval : Ext) (σ σ' : VSt)
    (hσ : runS sv (rowsCheckL O X R M B128 B256 e F C k) σ = σ')
    (hF : RoomA F) (hFi : F + 408 ≤ input) (he : input ≤ e)
    (hO : RoomA O) (hOF : O + 24 ≤ F) (hM : RoomA M) (hMF : M + 24 ≤ F) (h1 : RoomA B128) (h1F : B128 + 24 ≤ F)
    (h2 : RoomA B256) (h2F : B256 + 24 ≤ F) (hX : X + 24 * k ≤ F) (hR : R + 24 * k ≤ F) (hC : C + 24 ≤ F)
    (vone : σ.elts O = some o) (vM : σ.elts M = some mv) (v1 : σ.elts B128 = some b128) (v2 : σ.elts B256 = some b256)
    (vr : ∀ j, j < 20 → σ.elts (e + 24 * j) = some (rv j))
    (vab : ∀ i, i < k → σ.elts (X + 24 * i) = some (av i) ∧ σ.elts (R + 24 * i) = some (bv i)) (vc : σ.elts C = some cval) :
    (σ.ok → σ'.ok) ∧ (σ'.facts → σ.facts ∧ CommRingOps.mul (progForm o b128 b256 mv rv) (eqAcc o av bv k) = cval) ∧
    σ'.dig = σ.dig ∧ σ'.pool = σ.pool ∧ (∀ x, x + 24 ≤ F ∨ F + 408 ≤ x → σ'.elts x = σ.elts x) := by
  have hhe := heap_eq
  have hie := input_eq
  unfold rowsCheckL at hσ
  rw [runS_append, runS_append] at hσ
  unfold RoomA at hF hO hM h1 h2
  have hs : Shape F (F + 336) (rowsFormL O M B128 B256 e F) := by
    simp only [Shape, rowsFormL, RowsSpec.RoomA, RowsSpec.Tracked, reduceCtorEq, or_self, imp_false, implies_true, and_true, true_or,
      or_true, eq_self_iff_true]
    repeat' apply And.intro
    all_goals first | trivial | omega
  obtain ⟨sat, sfar, sok, sfa, sdi, spo⟩ := straight_val hsv F (F + 336) _ σ σ.elts hs (fun _ _ => rfl)
  generalize runS sv (rowsFormL O M B128 B256 e F) σ = σ1 at hσ sat sfar sok sfa sdi spo
  have r0 := vr 0 (by omega)
  have r1 := vr 1 (by omega)
  have r2 := vr 2 (by omega)
  have r3 := vr 3 (by omega)
  have r4 := vr 4 (by omega)
  have r5 := vr 5 (by omega)
  have r6 := vr 6 (by omega)
  have r7 := vr 7 (by omega)
  have r8 := vr 8 (by omega)
  have r9 := vr 9 (by omega)
  have r10 := vr 10 (by omega)
  have r11 := vr 11 (by omega)
  have r12 := vr 12 (by omega)
  have r13 := vr 13 (by omega)
  have r14 := vr 14 (by omega)
  have r15 := vr 15 (by omega)
  have r16 := vr 16 (by omega)
  have r17 := vr 17 (by omega)
  have r18 := vr 18 (by omega)
  have r19 := vr 19 (by omega)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19
  have dE1 : ∀ c c', c' < 408 → (e + c = F + c') = False := fun c c' h => ne_false_of (by omega)
  have dE2 : ∀ c', c' < 408 → (e = F + c') = False := fun c' h => ne_false_of (by omega)
  have dE3 : ∀ c, (e + c = F) = False := fun c => ne_false_of (by omega)
  have dE4 : (e = F) = False := ne_false_of (by omega)
  have dF1 : ∀ c, 0 < c → (F + c = F) = False := fun c h => ne_false_of (by omega)
  have dF2 : ∀ c, 0 < c → (F = F + c) = False := fun c h => ne_false_of (by omega)
  have dO1 : ∀ c, (O = F + c) = False := fun c => ne_false_of (by omega)
  have dO2 : (O = F) = False := ne_false_of (by omega)
  have dM1 : ∀ c, (M = F + c) = False := fun c => ne_false_of (by omega)
  have dM2 : (M = F) = False := ne_false_of (by omega)
  have d11 : ∀ c, (B128 = F + c) = False := fun c => ne_false_of (by omega)
  have d12 : (B128 = F) = False := ne_false_of (by omega)
  have d21 : ∀ c, (B256 = F + c) = False := fun c => ne_false_of (by omega)
  have d22 : (B256 = F) = False := ne_false_of (by omega)
  have hk : Known (rowsFormL O M B128 B256 e F) σ.elts := by
    simp (config := { decide := true }) (disch := omega) only [Nat.add_left_cancel_iff, true_and, Known, rowsFormL, updO, vO,
      FOp.val, Option.getD_some, Option.isSome_some, ↓reduceIte, eq_self_iff_true,
      r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, vone, vM, v1, v2,
      dE1, dE2, dE3, dE4, dF1, dF2, dO1, dO2, dM1, dM2, d11, d12, d21, d22, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero,
      reduceCtorEq, false_implies, implies_true, and_self, and_true]
  have vF0 : evalL (rowsFormL O M B128 B256 e F) σ.elts F = some (progForm o b128 b256 mv rv) := by
    simp (config := { decide := true }) (disch := omega) only [Nat.add_left_cancel_iff, rowsFormL, evalL, updO, vO, FOp.val,
      Option.getD_some, ↓reduceIte, eq_self_iff_true, progForm,
      r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, vone, vM, v1, v2,
      dE1, dE2, dE3, dE4, dF1, dF2, dO1, dO2, dM1, dM2, d11, d12, d21, d22, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  have vF := sat F (Or.inl ⟨by omega, by omega, by omega⟩)
  rw [vF0] at vF
  have hD : Room (F + 336) 72 := by unfold Room; omega
  have oneE : σ1.elts O = some o := by rw [sfar O (by omega)]; exact vone
  obtain ⟨eE, xE, oE, fE, dEq, pE⟩ := eqOf_val hsv O X R (F + 336) o av bv hD (by omega) k σ1 _ rfl oneE
    (fun i hi => ⟨by rw [sfar _ (by omega)]; exact (vab i hi).1, by rw [sfar _ (by omega)]; exact (vab i hi).2, by omega, by omega⟩)
  generalize runS sv (eqOfL O X R k (F + 336)) σ1 = σ2 at hσ eE xE oE fE dEq pE
  repeat rw [runS_flat hsv _ _ _ rfl] at hσ
  simp only [runS_nil] at hσ
  have fF2 := vF
  rw [← xE F (by omega)] at fF2
  obtain ⟨aM, xM, oM, fM, dMq, pM⟩ := op_put E I .mul F F (F + 336) σ2
  generalize Step.val1 E I (.op .mul F F (F + 336)) σ2 = σ3 at hσ aM xM oM fM dMq pM
  simp only [FOp.val, VSt.val_of _ fF2, VSt.val_of _ eE] at aM
  have cC : σ3.elts C = some cval := by rw [xM C (by omega), xE C (by omega), sfar C (by omega)]; exact vc
  have hsame : σ' = (σ3.need (σ3.has F ∧ σ3.has C)).fact (σ3.val F = σ3.val C) := hσ.symm
  subst hsame
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_, ?_⟩
  · have s3 := oM.mpr ⟨oE (sok h hk), by unfold Room; omega, VSt.has_of _ fF2, VSt.has_of _ eE, (by intro e; cases e), Or.inl rfl,
      Or.inr (by unfold SepN; omega)⟩
    exact ⟨s3, VSt.has_of _ aM, VSt.has_of _ cC⟩
  · obtain ⟨h0, h1⟩ := h
    refine ⟨by have h0' : σ3.facts := h0; rw [fM, fE, sfa] at h0'; exact h0', ?_⟩
    rw [VSt.val_of _ aM, VSt.val_of _ cC] at h1
    exact h1
  · show σ3.dig = _
    rw [dMq, dEq, sdi]
  · show σ3.pool = _
    rw [pM, pE, spo]
  · intro x hx
    show σ3.elts x = _
    rw [xM _ (by omega), xE _ (by omega), sfar _ (by omega)]

/-! ## The rows' check over the values -/

/-- What the values are after the rows' check. -/
structure RowsVals (p : Plan) (I : Bytes) (dg : List UInt8) (β : Ext) (N C : Nat) (σ0 σ : VSt) : Prop where
  ok : σ0.ok → σ.ok
  rows : σ.facts → σ0.facts ∧ scRun (sentRows p I) (fun _ => 4) [] CommRingOps.zero (coinsRows p I dg) =
    some (CommRingOps.mul (mle (eqTab (coinsRho p dg)) (coinsRows p I dg)) (CommRingOps.mul (CommRingOps.sub CommRingOps.one (rawRows p I))
      (Dsig.LastProof.rowForm β (Dsig.LastProof.m64E β) (rdRows p I 0) (rdRows p I 1) (rdRows p I 2) (rdRows p I 3) (qRows p I)
        (kapRows p I) (svRows p I) (cpRows p I) (cmRows p I) (vRows p I) (hRows p I))))
  dig : σ.dig = digRows p I dg
  pool : σ.pool = σ0.pool
  xi : ∀ i, i < 4 → σ.elts (N + 24 * i) = some (xiC dg i)
  rho : ∀ i, i < p.k → σ.elts (N + 96 + 24 * i) = some (rhoC dg i)
  powers : ∀ i, i < 64 → σ.elts (rowsPowers p N + 24 * i) = some (ringPow β i)
  b64 : σ.elts (rowsPowers p N + 1536) = some (ringPow β 64)
  b128 : σ.elts (rowsPowers p N + 1560) = some (ringPow β 128)
  b256 : σ.elts (rowsPowers p N + 1584) = some (ringPow β 256)
  r : ∀ i, i < p.k → σ.elts (rowsR p N + 24 * i) = some (rowsRC p I dg i)
  claim : σ.elts C = some (claimRows p I dg)
  sent : ∀ j, j < 4 * p.k + 20 → σ.elts (rowsAddr p + 24 * j) = some (elt I (rowsAddr p + 24 * j))
  frame : ∀ x, Tracked x → (x + 24 ≤ N ∨ N + 24 * rowsRooms p ≤ x) → x ≠ C →
    (x < rowsAddr p ∨ rowsAddr p + 24 * (4 * p.k + 20) ≤ x) → σ.elts x = σ0.elts x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- **The rows' check over the values.** From any values where `1`, `0` and `β` are in their rooms and the transcript is `dig`, the steps
of `rowsG` (`rowsL`) find known what they read, and what the check found is `AcceptsH`'s field `rows`. -/
theorem rows_vals {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (p : Plan) (s : Begun) (dig : List UInt8)
    (β : Ext) (C N : Nat) (σ0 σ : VSt) (hN : RoomA N) (hroom : N + 24 * rowsRooms p ≤ input)
    (hO : RoomA s.one) (hOn : s.one + 24 ≤ N) (hZ : RoomA s.naught) (hZn : s.naught + 24 ≤ N) (hB : RoomA s.beta)
    (hBn : s.beta + 24 ≤ N) (hC : RoomA C) (hCn : C + 24 ≤ N) (hCO : C ≠ s.one) (hCZ : C ≠ s.naught)
    (hfit : rowsAddr p + 24 * (4 * p.k + 20) ≤ 2 ^ 64)
    (hd : σ0.dig = dig) (vone : σ0.elts s.one = some (natToRing 1)) (vZ : σ0.elts s.naught = some (natToRing 0))
    (vB : σ0.elts s.beta = some β) (hσ : runS sv (rowsL p s proofAt C N) σ0 = σ) : RowsVals p I dig β N C σ0 σ := by
  have hhe := heap_eq
  have hie := input_eq
  have hpr : proofAt = input + 160 + 312 := rfl
  have hA : rowsAddr p = proofAt + p.rowsAt := rfl
  have hE : rowsEnd p = rowsAddr p + 96 * p.k := rfl
  have hP : rowsPowers p N = N + 96 + 24 * p.k := rfl
  have hR : rowsR p N = rowsPowers p N + 1632 := rfl
  have hF : rowsF p N = rowsR p N + 24 * p.k := rfl
  have hRo : rowsRooms p = 2 * p.k + 89 := rfl
  rw [two_pow_64] at hfit
  have aO := hO
  have aZ := hZ
  have aB := hB
  have aC := hC
  have hN1 := hN.1
  have hN2 := hN.2.1
  have hO1 := hO.1
  have hO2 := hO.2.1
  have hZ1 := hZ.1
  have hB1 := hB.1
  have hC1 := hC.1
  have RA : ∀ x, N ≤ x → x + 24 ≤ input → (x - N) % 24 = 0 → RoomA x := fun x h1 h2 h3 => roomA_of hN h1 h2 h3
  unfold rowsL at hσ
  rw [runS_append, runS_append, runS_append] at hσ
  -- the coins
  obtain ⟨dA, pA, fA, oA, xiA, rhoA, frA⟩ := coins_val hsv p.k N dig σ0 _ rfl hd (by omega) (by omega)
  generalize runS sv (rowsCoinsL N p.k) σ0 = σA at hσ dA pA fA oA xiA rhoA frA
  -- the powers
  have vBA : σA.elts s.beta = some β := by rw [frA _ (by omega)]; exact vB
  have vOA : σA.elts s.one = some (natToRing 1) := by rw [frA _ (by omega)]; exact vone
  obtain ⟨pwB, b64B, b128B, b256B, mB, frB, oB, fB, dB, pB⟩ := pows_val hsv (rowsPowers p N) s.beta s.one β σA _ rfl
    (RA _ (by omega) (by omega) (by omega)) (by omega) aB (by omega) aO (by omega) vBA vOA
  generalize runS sv (rowsPowsL (rowsPowers p N) s.beta s.one) σA = σB at hσ pwB b64B b128B b256B mB frB oB fB dB pB
  -- the rounds
  have vZB : σB.elts s.naught = some (natToRing 0) := by rw [frB _ (by omega), frA _ (by omega)]; exact vZ
  obtain ⟨dC, pC, fC, oC, rC, cC, sC, frC⟩ := rounds_part hsv p s.naught C (rowsR p N) (shaN p.k (shaN 3 dig)) σB _ rfl
    (by rw [dB, dA]) vZB aC aZ (Ne.symm hCZ) (by omega) (by omega) (by omega) (by rw [two_pow_64]; exact hfit)
  generalize runS sv (rowsRoundsL p proofAt s.naught C (rowsR p N)) σB = σC at hσ dC pC fC oC rC cC sC frC
  -- what each later step reads, through the rounds
  have sepC : ∀ x, Tracked x → x ≠ C → (x + 24 ≤ C ∨ C + 24 ≤ x) := fun x hx hxC => by
    rcases sep_U aC hx with e | sp
    · exact absurd e hxC
    · exact sp
  have thruC : ∀ x, Tracked x → x ≠ C → (x + 24 ≤ rowsR p N ∨ rowsR p N + 24 * p.k ≤ x) →
      (x < rowsAddr p ∨ rowsAddr p + 24 * (4 * p.k + 20) ≤ x) → σC.elts x = σB.elts x :=
    fun x hx hxC h2 h3 => frC x (sepC x hx hxC) h2 h3
  have vOC : σC.elts s.one = some (natToRing 1) := by
    rw [thruC _ (Or.inl aO) (Ne.symm hCO) (by omega) (by omega), frB _ (by omega)]; exact vOA
  have vMC : σC.elts (rowsPowers p N + 1608) = some (m64Val β) := by
    rw [thruC _ (Or.inl (RA _ (by omega) (by omega) (by omega))) (by omega) (by omega) (by omega)]; exact mB
  have v128C : σC.elts (rowsPowers p N + 1560) = some (ringPow β 128) := by
    rw [thruC _ (Or.inl (RA _ (by omega) (by omega) (by omega))) (by omega) (by omega) (by omega)]; exact b128B
  have v256C : σC.elts (rowsPowers p N + 1584) = some (ringPow β 256) := by
    rw [thruC _ (Or.inl (RA _ (by omega) (by omega) (by omega))) (by omega) (by omega) (by omega)]; exact b256B
  have rvC : ∀ j, j < 20 → σC.elts (proofAt + p.rowsAt + 96 * p.k + 24 * j) = some (rowVal p I j) := fun j hj => by
    have := sC (4 * p.k + j) (by omega)
    rw [show rowsAddr p + 24 * (4 * p.k + j) = proofAt + p.rowsAt + 96 * p.k + 24 * j by omega] at this
    exact this
  have rhoC' : ∀ i, i < p.k → σC.elts (N + 96 + 24 * i) = some (rhoC dig i) ∧ σC.elts (rowsR p N + 24 * i) = some (rowsRC p I dig i) :=
    fun i hi => ⟨by
      rw [thruC _ (Or.inl (RA _ (by omega) (by omega) (by omega))) (by omega) (by omega) (by omega), frB _ (by omega)]
      exact rhoA i hi, rC i hi⟩
  -- the form
  obtain ⟨oD, fD, dD, pD, frD⟩ := form_val hsv s.one (N + 96) (rowsR p N) (rowsPowers p N + 1608) (rowsPowers p N + 1560)
    (rowsPowers p N + 1584) (proofAt + p.rowsAt + 96 * p.k) (rowsF p N) C p.k (natToRing 1) (ringPow β 128) (ringPow β 256) (m64Val β) (rowVal p I) (rhoC dig) (rowsRC p I dig)
    (claimRows p I dig) σC σ hσ (RA _ (by omega) (by omega) (by omega)) (by omega) (by omega) aO (by omega)
    (RA _ (by omega) (by omega) (by omega)) (by omega) (RA _ (by omega) (by omega) (by omega)) (by omega) (RA _ (by omega) (by omega) (by omega)) (by omega)
    (by omega) (by omega) (by omega) vOC vMC v128C v256C rvC rhoC' cC
  have back : ∀ x, x + 24 ≤ rowsF p N ∨ rowsF p N + 408 ≤ x → σ.elts x = σC.elts x := frD
  refine ⟨fun h => oD (oC (oB (oA h))), fun h => ?_, by rw [dD, dC]; rfl, by rw [pD, pC, pB, pA], fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, ?_, ?_, ?_, fun i hi => ?_, ?_, fun j hj => ?_, fun x hx h1 h2 h3 => ?_⟩
  · obtain ⟨h0, h1⟩ := fD h
    refine ⟨by rw [fC, fB, fA] at h0; exact h0, ?_⟩
    have e1 : scRun (sentRows p I) (fun _ => 4) [] CommRingOps.zero (coinsRows p I dig) = some (claimRows p I dig) := by
      have := scRun_sent (rowsCoef p I) 4 CommRingOps.zero (by omega) (coinsRows p I dig) []
      rw [List.nil_append] at this
      unfold sentRows claimRows
      rw [claimsN_eq]
      exact this
    rw [natToRing_one, progForm_eq] at h1
    rw [e1, ← h1, eqAcc_eqPoints, mle_eqTab _ _ (by simp [coinsRho, coinsRows])]
    rfl
  · rw [back _ (by omega), thruC _ (Or.inl (RA _ (by omega) (by omega) (by omega))) (by omega) (by omega) (by omega), frB _ (by omega)]
    exact xiA i hi
  · rw [back _ (by omega)]
    exact (rhoC' i hi).1
  · rw [back _ (by omega), thruC _ (Or.inl (RA _ (by omega) (by omega) (by omega))) (by omega) (by omega) (by omega)]
    exact pwB i hi
  · rw [back _ (by omega), thruC _ (Or.inl (RA _ (by omega) (by omega) (by omega))) (by omega) (by omega) (by omega)]
    exact b64B
  · rw [back _ (by omega)]; exact v128C
  · rw [back _ (by omega)]; exact v256C
  · rw [back _ (by omega)]; exact rC i hi
  · rw [back _ (by omega)]; exact cC
  · rw [back _ (by omega)]; exact sC j hj
  · rcases hx with hx' | hx'
    · have hx'' := hx'
      unfold RoomA at hx''
      rw [back _ (by omega), thruC _ (Or.inl hx') h2 (by omega) h3, frB _ (by omega), frA _ (by omega)]
    · rw [back _ (by omega), thruC _ (Or.inr hx') h2 (by omega) h3, frB _ (by omega), frA _ (by omega)]

/-! ## The public rows: the code -/

/-- The section of `mainG` from the public rows at `ξ` and `β` to `pub`: `γ`, the table `eq(ξ, ·)`, the 39 words of the statement into
three columns, and their combination by `1, β^128, β^256`. It returns the rooms of `γ` and of `pub`. -/
def pubG (xi powers b128 b256 : Nat) : Gen (Nat × Nat) := do
  let gamma ← room 1
  challengeTo gamma
  let eqxi ← eqTableNew xi 4
  let columns ← room 3
  for i in [0:3] do copyTo (columns + 24 * i) (eqxi + 24 * i)
  let bits ← room 1
  for j in [0:statementWords] do
    put (.word bits (statementAt + 8 * j) powers)
    mulAddTo (columns + 24 * (j % 3)) (eqxi + 24 * (3 + j / 3)) bits
  let pub ← comb3New b128 b256 columns (columns + 24) (columns + 48)
  return (gamma, pub)

/-- The loop over the words: word `j` at `β` to `Bt`, then into column `j % 3` by `eq(ξ, 3 + j / 3)`. -/
def pubLoopL (Cl Ex Bt P m : Nat) : List Step :=
  (List.range m).flatMap fun j => [.word Bt (statementAt + 8 * j) P, .op .mulAdd (Cl + 24 * (j % 3)) (Ex + 24 * (3 + j / 3)) Bt]

/-- The steps `pubG` makes. -/
def pubL (X P B128 B256 N : Nat) : List Step :=
  [.challenge N, .eqTable (N + 24) X 4] ++ (List.range 3).flatMap (fun j => [.copy (N + 408 + 24 * j) (N + 24 + 24 * j)]) ++
    pubLoopL (N + 408) (N + 24) (N + 480) P statementWords ++
    [.copy (N + 504) (N + 408), .op .mulAdd (N + 504) B128 (N + 408 + 24), .op .mulAdd (N + 504) B256 (N + 408 + 48)]

theorem pubG_makes (m : Bool) (xi powers b128 b256 N : Nat) :
    Makes m (pubG xi powers b128 b256) N (N, N + 504) (pubL xi powers b128 b256 N) 22 := by
  unfold pubG
  have h16 : (2 : Nat) ^ 4 = 16 := rfl
  refine makes_congr (
    makes_bind (N + 24) (makes_room m N 1) (by omega) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (N + 408) (makes_eqTableNew m (N + 24) xi 4) (by rw [h16]) <|
    makes_bind (N + 480) (makes_room m (N + 408) 3) (by omega) <|
    makes_bind0 (makes_forIn_range0 m 0 3 _ (N + 480) (fun j => [.copy (N + 408 + 24 * (0 + j)) (N + 24 + 24 * (0 + j))])
      (fun j _ => makes_bind0 (makes_put m _ _) (makes_pure m _ _))) <|
    makes_bind (N + 504) (makes_room m (N + 480) 1) (by omega) <|
    makes_bind0 (makes_forIn_range0 m 0 statementWords _ (N + 504) (fun j => [.word (N + 480) (statementAt + 8 * (0 + j)) powers,
        .op .mulAdd (N + 408 + 24 * ((0 + j) % 3)) (N + 24 + 24 * (3 + (0 + j) / 3)) (N + 480)])
      (fun j _ => makes_bind0 (makes_put m _ _) (makes_bind0 (makes_put m _ _) (makes_pure m _ _)))) <|
    makes_bind (N + 528) (makes_comb3New m (N + 504) _ _ _ _ _) (by omega) <|
    makes_pure m _ _) ?_ ?_
  · simp only [pubL, pubLoopL, Nat.zero_add, Nat.sub_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
      List.singleton_append]
  · rw [h16]

/-! ## The public rows: the values -/

/-- The statement's 39 words, as numbers. -/
def stmtOf (I : Bytes) : List Nat :=
  (List.range statementWords).map fun j => (SolanaLift.Asm.get64 I (adr (statementAt + 8 * j))).toNat

/-- Word `j` of the statement at `β`: the sum of the powers of `β` at its set bits. -/
def wordV (I : Bytes) (β : Ext) (j : Nat) : Ext :=
  sumTo (fun u => if (SolanaLift.Asm.get64 I (adr (statementAt + 8 * j))).toNat.testBit u then ringPow β u else CommRingOps.zero) 64

/-- The columns after `j` words: column `e` holds `g e` and, for each word `j' < j` in it, `g (3 + j' / 3)` times the word. -/
def colAcc (g W : Nat → Ext) (e : Nat) : Nat → Ext
  | 0 => g e
  | j + 1 => if j % 3 = e then CommRingOps.add (colAcc g W e j) (CommRingOps.mul (g (3 + j / 3)) (W j)) else colAcc g W e j

theorem colAcc_succ (g W : Nat → Ext) (e j : Nat) : colAcc g W e (j + 1) =
    if j % 3 = e then CommRingOps.add (colAcc g W e j) (CommRingOps.mul (g (3 + j / 3)) (W j)) else colAcc g W e j := rfl

theorem pubLoop_val {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (Cl Ex P : Nat) (β : Ext) (g : Nat → Ext)
    (hCl : heap + 128 ≤ Cl) (hroom : Cl + 96 ≤ input) (hEx : Ex + 24 * 16 ≤ Cl) (hP : P + 24 * 64 ≤ Cl) :
    ∀ (m : Nat) (σ σ' : VSt), runS sv (pubLoopL Cl Ex (Cl + 72) P m) σ = σ' → m ≤ 39 →
      (∀ u, u < 64 → σ.elts (P + 24 * u) = some (ringPow β u)) → (∀ t, t < 16 → σ.elts (Ex + 24 * t) = some (g t)) →
      (∀ e, e < 3 → σ.elts (Cl + 24 * e) = some (g e)) →
      (∀ e, e < 3 → σ'.elts (Cl + 24 * e) = some (colAcc g (wordV I β) e m)) ∧
      (∀ x, x + 24 ≤ Cl ∨ Cl + 96 ≤ x → σ'.elts x = σ.elts x) ∧
      (σ.ok → σ'.ok) ∧ σ'.facts = σ.facts ∧ σ'.dig = σ.dig ∧ σ'.pool = σ.pool
  | 0, σ, σ', hσ, _, _, _, hc => by
    subst hσ
    exact ⟨hc, fun _ _ => rfl, id, rfl, rfl, rfl⟩
  | m + 1, σ, σ', hσ, hm, hp, ht, hc => by
    obtain ⟨c0, x0, o0, f0, d0, p0⟩ := pubLoop_val hsv Cl Ex P β g hCl hroom hEx hP m σ _ rfl (by omega) hp ht hc
    have hL : pubLoopL Cl Ex (Cl + 72) P (m + 1) = pubLoopL Cl Ex (Cl + 72) P m ++
        [.word (Cl + 72) (statementAt + 8 * m) P, .op .mulAdd (Cl + 24 * (m % 3)) (Ex + 24 * (3 + m / 3)) (Cl + 72)] := by
      simp [pubLoopL, List.range_succ, List.flatMap_append]
    rw [hL, runS_append] at hσ
    repeat rw [runS_flat hsv _ _ _ rfl] at hσ
    simp only [runS_nil] at hσ
    generalize runS sv (pubLoopL Cl Ex (Cl + 72) P m) σ = σ0 at hσ c0 x0 o0 f0 d0 p0
    have hst : statementAt = input + 160 := rfl
    have hie := input_eq
    have pw : ∀ u, u < 64 → σ0.elts (P + 24 * u) = some (ringPow β u) := fun u hu => by rw [x0 _ (by omega)]; exact hp u hu
    obtain ⟨e1, x1, o1, f1, d1, p1⟩ := word_put E I (Cl + 72) (statementAt + 8 * m) P σ0
    generalize Step.val1 E I (.word (Cl + 72) (statementAt + 8 * m) P) σ0 = σ1 at hσ e1 x1 o1 f1 d1 p1
    have hw : sumTo (fun j => if (SolanaLift.Asm.get64 I (adr (statementAt + 8 * m))).toNat.testBit j then σ0.val (P + 24 * j)
        else CommRingOps.zero) 64 = wordV I β m := by
      unfold wordV
      apply sumTo_congr
      intro u hu
      rw [VSt.val_of _ (pw u hu)]
    rw [hw] at e1
    have hmd : m % 3 < 3 := Nat.mod_lt _ (by omega)
    have hq : 3 + m / 3 < 16 := by omega
    have cd : σ1.elts (Cl + 24 * (m % 3)) = some (colAcc g (wordV I β) (m % 3) m) := by
      rw [x1 _ (by omega)]; exact c0 _ hmd
    have ta : σ1.elts (Ex + 24 * (3 + m / 3)) = some (g (3 + m / 3)) := by
      rw [x1 _ (by omega), x0 _ (by omega)]; exact ht _ hq
    obtain ⟨e2, x2, o2, f2, d2, p2⟩ := op_put E I .mulAdd (Cl + 24 * (m % 3)) (Ex + 24 * (3 + m / 3)) (Cl + 72) σ1
    rw [hσ] at e2 x2 o2 f2 d2 p2
    simp only [FOp.val, VSt.val_of _ cd, VSt.val_of _ ta, VSt.val_of _ e1] at e2
    refine ⟨fun e he => ?_, fun x hx => ?_, fun h => ?_, by rw [f2, f1, f0], by rw [d2, d1, d0], by rw [p2, p1, p0]⟩
    · rw [colAcc_succ]
      by_cases hem : m % 3 = e
      · subst hem
        rw [e2, if_pos rfl]
      · rw [if_neg hem, x2 _ (by omega), x1 _ (by omega)]
        exact c0 e he
    · rw [x2 _ (by omega), x1 _ (by omega)]
      exact x0 x hx
    · have s1 := o1.mpr ⟨o0 h, by unfold Room; omega, by omega, by omega, fun j hj => VSt.has_of _ (pw j hj)⟩
      exact o2.mpr ⟨s1, by unfold Room; omega, VSt.has_of _ ta, VSt.has_of _ e1, fun _ => VSt.has_of _ cd,
        Or.inr (by unfold SepN; omega), Or.inr (by unfold SepN; omega)⟩

/-! ## The public rows at `ξ` and `β` are `pubE` -/

theorem sumTo_succ' (f : Nat → Ext) (n : Nat) : sumTo f (n + 1) = CommRingOps.add (sumTo f n) (f n) := rfl

theorem sumTo_split' (f : Nat → Ext) (a : Nat) : ∀ b, sumTo f (a + b) = CommRingOps.add (sumTo f a) (sumTo (fun i => f (a + i)) b)
  | 0 => (add_zero _).symm
  | b + 1 => by
    rw [← Nat.add_assoc, sumTo_succ', sumTo_split' f a b, sumTo_succ', add_assoc]

theorem colAcc_three (g W : Nat → Ext) (e : Nat) (he : e < 3) :
    ∀ m, colAcc g W e (3 * m) = CommRingOps.add (g e) (sumTo (fun i => CommRingOps.mul (g (3 + i)) (W (3 * i + e))) m)
  | 0 => (add_zero _).symm
  | m + 1 => by
    have ih := colAcc_three g W e he m
    rw [show 3 * (m + 1) = 3 * m + 2 + 1 by omega, colAcc_succ, colAcc_succ, colAcc_succ, sumTo_succ', ih,
      show (3 * m + 2) % 3 = 2 by omega, show (3 * m + 1) % 3 = 1 by omega, show (3 * m) % 3 = 0 by omega,
      show (3 * m + 2) / 3 = m by omega, show (3 * m + 1) / 3 = m by omega, show (3 * m) / 3 = m by omega]
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl
    · rw [if_neg (by decide), if_neg (by decide), if_pos rfl, add_assoc]
      rfl
    · rw [if_neg (by decide), if_pos rfl, if_neg (by decide), add_assoc]
    · rw [if_pos rfl, if_neg (by decide), if_neg (by decide), add_assoc]

theorem sum3_lin (g W : Nat → Ext) (c d : Ext) : ∀ n,
    sumTo (fun i => CommRingOps.mul (g (3 + i)) (CommRingOps.add (W (3 * i + 0))
      (CommRingOps.add (CommRingOps.mul c (W (3 * i + 1))) (CommRingOps.mul d (W (3 * i + 2)))))) n =
    CommRingOps.add (sumTo (fun i => CommRingOps.mul (g (3 + i)) (W (3 * i + 0))) n)
      (CommRingOps.add (CommRingOps.mul c (sumTo (fun i => CommRingOps.mul (g (3 + i)) (W (3 * i + 1))) n))
        (CommRingOps.mul d (sumTo (fun i => CommRingOps.mul (g (3 + i)) (W (3 * i + 2))) n)))
  | 0 => by
    show (CommRingOps.zero : Ext) = CommRingOps.add CommRingOps.zero (CommRingOps.add (CommRingOps.mul c CommRingOps.zero)
      (CommRingOps.mul d CommRingOps.zero))
    field_alg
  | n + 1 => by
    rw [sumTo_succ', sumTo_succ', sumTo_succ', sumTo_succ', sum3_lin g W c d n]
    generalize sumTo (fun i => CommRingOps.mul (g (3 + i)) (W (3 * i + 0))) n = A
    generalize sumTo (fun i => CommRingOps.mul (g (3 + i)) (W (3 * i + 1))) n = B
    generalize sumTo (fun i => CommRingOps.mul (g (3 + i)) (W (3 * i + 2))) n = C
    field_alg

theorem bits_evN (β : Ext) (w : Nat) : Dsig.Crypto.DovetailBitLift.evN β (PanZk.Zkvm.LastProofSteps.bitsOf w) =
    sumTo (fun u => if w.testBit u then ringPow β u else CommRingOps.zero) 64 := by
  unfold PanZk.Zkvm.LastProofSteps.bitsOf
  rw [Dsig.LastProof.evN_range]
  apply sumTo_congr
  intro u _
  cases w.testBit u
  · show CommRingOps.mul (ringPow β u) (natToRing 0) = _
    exact mul_zero _
  · show CommRingOps.mul (ringPow β u) (natToRing 1) = _
    rw [natToRing_one]
    exact mul_one _

theorem stmt_getD (I : Bytes) (j : Nat) (hj : j < 39) :
    (stmtOf I).getD j 0 = (SolanaLift.Asm.get64 I (adr (statementAt + 8 * j))).toNat := by
  simp [stmtOf, statementWords, List.getD_eq_getElem?_getD, hj]

/-- Public row `3 + i` at `β`: the three words of statement row `i`. -/
theorem pub_row (β : Ext) (I : Bytes) (i : Nat) (hi : i < 13) :
    Dsig.Crypto.DovetailBitLift.evN β (Dsig.LastProof.kron (PanZk.Zkvm.LastProofSteps.pubOf (stmtOf I) (3 + i)).get) =
      CommRingOps.add (wordV I β (3 * i + 0)) (CommRingOps.add (CommRingOps.mul (ringPow β 128) (wordV I β (3 * i + 1)))
        (CommRingOps.mul (ringPow β 256) (wordV I β (3 * i + 2)))) := by
  rw [show PanZk.Zkvm.LastProofSteps.pubOf (stmtOf I) (3 + i) = ⟨PanZk.Zkvm.LastProofSteps.bitsOf ((stmtOf I).getD (3 * i) 0),
    PanZk.Zkvm.LastProofSteps.bitsOf ((stmtOf I).getD (3 * i + 1) 0), PanZk.Zkvm.LastProofSteps.bitsOf ((stmtOf I).getD (3 * i + 2) 0)⟩
    by rw [Nat.add_comm]; rfl]
  rw [Dsig.LastProof.evN_kron _ _ (by simp [Dsig.LastProof.Limbs.get, PanZk.Zkvm.LastProofSteps.bitsOf])
    (by simp [Dsig.LastProof.Limbs.get, PanZk.Zkvm.LastProofSteps.bitsOf])]
  simp only [Dsig.LastProof.Limbs.get]
  rw [bits_evN, bits_evN, bits_evN, stmt_getD I _ (by omega), stmt_getD I _ (by omega), stmt_getD I _ (by omega)]
  rfl

theorem sumTo_16 (F : Nat → Ext) : sumTo F 16 = CommRingOps.add (sumTo F 3) (sumTo (fun i => F (3 + i)) 13) :=
  sumTo_split' F 3 13

/-- **The program's public rows are `pubE`**: the three columns by `1, β^128, β^256`. -/
theorem pub_eq (β : Ext) (ξs : List Ext) (I : Bytes) :
    CommRingOps.add (CommRingOps.add (colAcc (eqTab ξs) (wordV I β) 0 39)
        (CommRingOps.mul (ringPow β 128) (colAcc (eqTab ξs) (wordV I β) 1 39)))
      (CommRingOps.mul (ringPow β 256) (colAcc (eqTab ξs) (wordV I β) 2 39)) =
    Dsig.LastProof.pubE β ξs (PanZk.Zkvm.LastProofSteps.pubOf (stmtOf I)) := by
  rw [show (39 : Nat) = 3 * 13 from rfl, colAcc_three _ _ 0 (by omega), colAcc_three _ _ 1 (by omega),
    colAcc_three _ _ 2 (by omega)]
  have hf : ∀ i, i < 13 → CommRingOps.mul (eqTab ξs (3 + i))
      (Dsig.Crypto.DovetailBitLift.evN β (Dsig.LastProof.kron (PanZk.Zkvm.LastProofSteps.pubOf (stmtOf I) (3 + i)).get)) =
      CommRingOps.mul (eqTab ξs (3 + i)) (CommRingOps.add (wordV I β (3 * i + 0))
        (CommRingOps.add (CommRingOps.mul (ringPow β 128) (wordV I β (3 * i + 1)))
          (CommRingOps.mul (ringPow β 256) (wordV I β (3 * i + 2))))) := fun i hi => by rw [pub_row β I i hi]
  have e0 : Dsig.Crypto.DovetailBitLift.evN β (Dsig.LastProof.kron (PanZk.Zkvm.LastProofSteps.pubOf (stmtOf I) 0).get) =
      CommRingOps.add (CommRingOps.add (natToRing 1) (CommRingOps.mul β CommRingOps.zero))
        (CommRingOps.add (CommRingOps.mul (ringPow β 128) CommRingOps.zero) (CommRingOps.mul (ringPow β 256) CommRingOps.zero)) := by
    rw [Dsig.LastProof.evN_kron _ _ (by simp [PanZk.Zkvm.LastProofSteps.pubOf, Dsig.LastProof.Limbs.get])
      (by simp [PanZk.Zkvm.LastProofSteps.pubOf, Dsig.LastProof.Limbs.get])]
    rfl
  have e1 : Dsig.Crypto.DovetailBitLift.evN β (Dsig.LastProof.kron (PanZk.Zkvm.LastProofSteps.pubOf (stmtOf I) 1).get) =
      CommRingOps.add CommRingOps.zero
        (CommRingOps.add (CommRingOps.mul (ringPow β 128) (CommRingOps.add (natToRing 1) (CommRingOps.mul β CommRingOps.zero)))
          (CommRingOps.mul (ringPow β 256) CommRingOps.zero)) := by
    rw [Dsig.LastProof.evN_kron _ _ (by simp [PanZk.Zkvm.LastProofSteps.pubOf, Dsig.LastProof.Limbs.get])
      (by simp [PanZk.Zkvm.LastProofSteps.pubOf, Dsig.LastProof.Limbs.get])]
    rfl
  have e2 : Dsig.Crypto.DovetailBitLift.evN β (Dsig.LastProof.kron (PanZk.Zkvm.LastProofSteps.pubOf (stmtOf I) 2).get) =
      CommRingOps.add CommRingOps.zero
        (CommRingOps.add (CommRingOps.mul (ringPow β 128) CommRingOps.zero)
          (CommRingOps.mul (ringPow β 256) (CommRingOps.add (natToRing 1) (CommRingOps.mul β CommRingOps.zero)))) := by
    rw [Dsig.LastProof.evN_kron _ _ (by simp [PanZk.Zkvm.LastProofSteps.pubOf, Dsig.LastProof.Limbs.get])
      (by simp [PanZk.Zkvm.LastProofSteps.pubOf, Dsig.LastProof.Limbs.get])]
    rfl
  unfold Dsig.LastProof.pubE
  rw [sumTo_16, Dsig.LastProof.sumTo_three, sumTo_congr 13 hf, sum3_lin, e0, e1, e2, natToRing_one]
  generalize sumTo (fun i => CommRingOps.mul (eqTab ξs (3 + i)) (wordV I β (3 * i + 0))) 13 = S0
  generalize sumTo (fun i => CommRingOps.mul (eqTab ξs (3 + i)) (wordV I β (3 * i + 1))) 13 = S1
  generalize sumTo (fun i => CommRingOps.mul (eqTab ξs (3 + i)) (wordV I β (3 * i + 2))) 13 = S2
  generalize ringPow β 128 = A
  generalize ringPow β 256 = B
  field_alg

/-- What the values are after the public rows. -/
structure PubVals (I : Bytes) (dg : List UInt8) (β : Ext) (ξ : Nat → Ext) (N : Nat) (σ0 σ : VSt) : Prop where
  ok : σ0.ok → σ.ok
  facts : σ.facts = σ0.facts
  dig : σ.dig = dg
  pool : σ.pool = σ0.pool
  /-- `γ`, from the digest as it is. -/
  gamma : σ.elts N = some (coinOf dg)
  /-- The public rows at `ξ` and `β`. -/
  pub : σ.elts (N + 504) = some (Dsig.LastProof.pubE β ((List.range 4).map ξ) (PanZk.Zkvm.LastProofSteps.pubOf (stmtOf I)))
  frame : ∀ x, x + 24 ≤ N ∨ N + 528 ≤ x → σ.elts x = σ0.elts x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- **The public rows over the values.** From values where `ξ` is at `X`, the powers of `β` below the 64th at `P` and `β^128`, `β^256`
at `B128`, `B256`, the steps of `pubG` (`pubL`) find known what they read, draw `γ` and leave `pubE β ξ (pubOf (stmtOf I))` at `pub`. -/
theorem pub_vals {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (X P B128 B256 N : Nat) (β : Ext)
    (ξ : Nat → Ext) (dg : List UInt8) (σ0 σ : VSt) (hσ : runS sv (pubL X P B128 B256 N) σ0 = σ)
    (hN : heap + 128 ≤ N) (hroom : N + 528 ≤ input) (hX : X + 96 ≤ N) (hP : P + 1536 ≤ N) (h1 : B128 + 24 ≤ N)
    (h2 : B256 + 24 ≤ N) (hd : σ0.dig = dg) (vxi : ∀ i, i < 4 → σ0.elts (X + 24 * i) = some (ξ i))
    (vp : ∀ u, u < 64 → σ0.elts (P + 24 * u) = some (ringPow β u)) (v1 : σ0.elts B128 = some (ringPow β 128))
    (v2 : σ0.elts B256 = some (ringPow β 256)) : PubVals I dg β ξ N σ0 σ := by
  have hhe := heap_eq
  have hie := input_eq
  have hc3 : (List.range 3).flatMap (fun j => [Step.copy (N + 408 + 24 * j) (N + 24 + 24 * j)]) =
      [.copy (N + 408) (N + 24), .copy (N + 432) (N + 48), .copy (N + 456) (N + 72)] := rfl
  unfold pubL at hσ
  rw [hc3, runS_append, runS_append, runS_append] at hσ
  repeat rw [runS_flat hsv _ _ _ rfl] at hσ
  simp only [runS_nil] at hσ
  -- `γ`
  obtain ⟨a0, x0, o0, f0, d0, p0⟩ := challenge_put E I N σ0
  generalize Step.val1 E I (.challenge N) σ0 = σ1 at hσ a0 x0 o0 f0 d0 p0
  -- `eq(ξ, ·)`
  obtain ⟨t2, x2, o2, f2, d2, p2⟩ := eqTable_val E I (N + 24) X 4 σ1
  generalize Step.val1 E I (.eqTable (N + 24) X 4) σ1 = σ2 at hσ t2 x2 o2 f2 d2 p2
  have h16 : (2 : Nat) ^ 4 = 16 := rfl
  rw [h16] at t2 x2 o2
  have xi1 : ∀ i, i < 4 → σ1.elts (X + 24 * i) = some (ξ i) := fun i hi => by rw [x0 _ (by omega)]; exact vxi i hi
  have hξ : (List.range 4).map (fun j => σ1.val (X + 24 * j)) = (List.range 4).map ξ :=
    List.map_congr_left fun j hj => VSt.val_of _ (xi1 j (List.mem_range.mp hj))
  rw [hξ] at t2
  -- the three columns start as `eq(ξ, 0 .. 2)`
  obtain ⟨c3, y3, o3, f3, d3, p3⟩ := copy_put E I (N + 408) (N + 24) σ2
  generalize Step.val1 E I (.copy (N + 408) (N + 24)) σ2 = σ3 at hσ c3 y3 o3 f3 d3 p3
  obtain ⟨c4, y4, o4, f4, d4, p4⟩ := copy_put E I (N + 432) (N + 48) σ3
  generalize Step.val1 E I (.copy (N + 432) (N + 48)) σ3 = σ4 at hσ c4 y4 o4 f4 d4 p4
  obtain ⟨c5, y5, o5, f5, d5, p5⟩ := copy_put E I (N + 456) (N + 72) σ4
  generalize Step.val1 E I (.copy (N + 456) (N + 72)) σ4 = σ5 at hσ c5 y5 o5 f5 d5 p5
  have g0 : σ2.elts (N + 24) = some (eqTab ((List.range 4).map ξ) 0) := by
    have := t2 0 (by omega); rwa [Nat.mul_zero, Nat.add_zero] at this
  have g1 : σ3.elts (N + 48) = some (eqTab ((List.range 4).map ξ) 1) := by
    rw [y3 _ (by omega)]; exact t2 1 (by omega)
  have g2 : σ4.elts (N + 72) = some (eqTab ((List.range 4).map ξ) 2) := by
    rw [y4 _ (by omega), y3 _ (by omega)]; exact t2 2 (by omega)
  rw [VSt.val_of _ g0] at c3
  rw [VSt.val_of _ g1] at c4
  rw [VSt.val_of _ g2] at c5
  -- the loop over the words
  have back5 : ∀ x, x + 24 ≤ N + 408 → σ5.elts x = σ2.elts x := fun x hx => by
    rw [y5 _ (by omega), y4 _ (by omega), y3 _ (by omega)]
  obtain ⟨lc, lx, lo, lf, ld, lp⟩ := pubLoop_val hsv (N + 408) (N + 24) P β (eqTab ((List.range 4).map ξ)) (by omega)
    (by omega) (by omega) (by omega) statementWords σ5 _ rfl (by decide)
    (fun u hu => by rw [back5 _ (by omega), x2 _ (by omega), x0 _ (by omega)]; exact vp u hu)
    (fun t ht => by rw [back5 _ (by omega)]; exact t2 t ht)
    (fun e he => by
      rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl
      · rw [y5 _ (by omega), y4 _ (by omega)]; exact c3
      · rw [y5 _ (by omega)]; exact c4
      · exact c5)
  generalize runS sv (pubLoopL (N + 408) (N + 24) (N + 480) P statementWords) σ5 = σ6 at hσ lc lx lo lf ld lp
  -- `pub`
  have q0 := lc 0 (by omega)
  have q1 := lc 1 (by omega)
  have q2 := lc 2 (by omega)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul] at q0 q1 q2
  obtain ⟨c7, y7, o7, f7, d7, p7⟩ := copy_put E I (N + 504) (N + 408) σ6
  generalize Step.val1 E I (.copy (N + 504) (N + 408)) σ6 = σ7 at hσ c7 y7 o7 f7 d7 p7
  rw [VSt.val_of _ q0] at c7
  have b17 : σ7.elts B128 = some (ringPow β 128) := by
    rw [y7 _ (by omega), lx _ (by omega), back5 _ (by omega), x2 _ (by omega), x0 _ (by omega)]; exact v1
  have q17 : σ7.elts (N + 408 + 24) = some (colAcc (eqTab ((List.range 4).map ξ)) (wordV I β) 1 statementWords) := by
    rw [y7 _ (by omega)]; exact q1
  obtain ⟨c8, y8, o8, f8, d8, p8⟩ := op_put E I .mulAdd (N + 504) B128 (N + 408 + 24) σ7
  generalize Step.val1 E I (.op .mulAdd (N + 504) B128 (N + 408 + 24)) σ7 = σ8 at hσ c8 y8 o8 f8 d8 p8
  simp only [FOp.val, VSt.val_of _ c7, VSt.val_of _ b17, VSt.val_of _ q17] at c8
  have b28 : σ8.elts B256 = some (ringPow β 256) := by
    rw [y8 _ (by omega), y7 _ (by omega), lx _ (by omega), back5 _ (by omega), x2 _ (by omega), x0 _ (by omega)]; exact v2
  have q28 : σ8.elts (N + 408 + 48) = some (colAcc (eqTab ((List.range 4).map ξ)) (wordV I β) 2 statementWords) := by
    rw [y8 _ (by omega), y7 _ (by omega)]; exact q2
  obtain ⟨c9, y9, o9, f9, d9, p9⟩ := op_put E I .mulAdd (N + 504) B256 (N + 408 + 48) σ8
  rw [hσ] at c9 y9 o9 f9 d9 p9
  simp only [FOp.val, VSt.val_of _ c8, VSt.val_of _ b28, VSt.val_of _ q28] at c9
  refine ⟨fun h => ?_, by rw [f9, f8, f7, lf, f5, f4, f3, f2, f0], by rw [d9, d8, d7, ld, d5, d4, d3, d2, d0, hd],
    by rw [p9, p8, p7, lp, p5, p4, p3, p2, p0], ?_, ?_, fun x hx => ?_⟩
  · have s1 := o0.mpr ⟨h, by unfold Room; omega⟩
    have s2 := o2.mpr ⟨s1, by unfold Room; omega, by omega, by omega, Or.inr (by omega),
      fun j hj => VSt.has_of _ (xi1 j hj)⟩
    have s3 := o3.mpr ⟨s2, by unfold Room; omega, VSt.has_of _ g0, Or.inr (by unfold SepN; omega)⟩
    have s4 := o4.mpr ⟨s3, by unfold Room; omega, VSt.has_of _ g1, Or.inr (by unfold SepN; omega)⟩
    have s5 := o5.mpr ⟨s4, by unfold Room; omega, VSt.has_of _ g2, Or.inr (by unfold SepN; omega)⟩
    have s7 := o7.mpr ⟨lo s5, by unfold Room; omega, VSt.has_of _ q0, Or.inr (by unfold SepN; omega)⟩
    have s8 := o8.mpr ⟨s7, by unfold Room; omega, VSt.has_of _ b17, VSt.has_of _ q17, fun _ => VSt.has_of _ c7,
      Or.inr (by unfold SepN; omega), Or.inr (by unfold SepN; omega)⟩
    exact o9.mpr ⟨s8, by unfold Room; omega, VSt.has_of _ b28, VSt.has_of _ q28, fun _ => VSt.has_of _ c8,
      Or.inr (by unfold SepN; omega), Or.inr (by unfold SepN; omega)⟩
  · rw [y9 _ (by omega), y8 _ (by omega), y7 _ (by omega), lx _ (by omega), back5 _ (by omega), x2 _ (by omega), a0, hd]
  · rw [c9]
    exact congrArg some (pub_eq β ((List.range 4).map ξ) I)
  · rw [y9 _ (by omega), y8 _ (by omega), y7 _ (by omega), lx _ (by omega), y5 _ (by omega), y4 _ (by omega), y3 _ (by omega),
      x2 _ (by omega), x0 _ (by omega)]

#assert_std_axioms SolanaLift.LastProof.RowsSpec.straight_val SolanaLift.LastProof.rows_vals SolanaLift.LastProof.rowsG_makes
  SolanaLift.LastProof.pub_vals SolanaLift.LastProof.pubG_makes SolanaLift.LastProof.pub_eq

end SolanaLift.LastProof
