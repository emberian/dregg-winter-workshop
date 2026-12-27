import Dsig.Emit.MlDsa65ResidueSound
import Dsig.Emit.MlDsa65KSound
import Dsig.Emit.MlDsaByteBridge

/-! # `mldsa65_residue` soundness at the byte level

`mlDsa65Residue_sound_witness` concludes `verifyDecoded` on the signature `(ctildeOf, zResOf,
hintOf)` that a satisfying assignment carries. With the public columns tied to a byte public key
(`A_hat = ExpandA(rho)`, `t1` as `pkDecode` reads it, `mu = H(H(pk) || M')` of the FIPS 204
`Verify` message), the encoding `sigEncode` of that signature is a byte signature that
`ML-DSA.Verify` (Algorithm 3) accepts on `(pk, msg, ctx)`.
-/
namespace Dsig.Emit.MlDsa

set_option autoImplicit false

open Dsig.Piop Dsig.Ir

/-- A satisfying assignment of `mlDsa65ResidueDescriptor` whose public columns hold the key `pk`
    and the message `(msg, ctx)` yields a byte signature that FIPS 204 `ML-DSA.Verify` accepts. -/
theorem mlDsa65Residue_sound_bytes {pub wit : TableAssignment}
    (hsat : SatEval mlDsa65ResidueDescriptor pub wit)
    (pk msg ctx : List UInt8) (aHat A : Nat → Nat → Nat → Nat)
    (hctx : ctx.length ≤ 255) (hpk : pk.length = 1952) (hAexp : expandA (pk.take 32) = some aHat)
    (hA : PublicAResidue pub aHat A) (hT : PublicT1Residue pub (pkT1 pk))
    (hmu : PublicMu pub (muOf pk ([0, UInt8.ofNat ctx.length] ++ ctx ++ msg))) :
    verify 2 pk msg ctx (sigEncode (ctildeOf pub wit) (zResOf pub wit) (hintOf pub wit)) = true :=
  verify_sigEncode 2 pk msg ctx aHat _ _ _ hctx hpk hAexp
    (mlDsa65Residue_sound_witness hsat aHat A (pkT1 pk) _ hA hT hmu)

/-- Existential form: some byte signature is accepted. -/
theorem mlDsa65Residue_sound_bytes_exists {pub wit : TableAssignment}
    (hsat : SatEval mlDsa65ResidueDescriptor pub wit)
    (pk msg ctx : List UInt8) (aHat A : Nat → Nat → Nat → Nat)
    (hctx : ctx.length ≤ 255) (hpk : pk.length = 1952) (hAexp : expandA (pk.take 32) = some aHat)
    (hA : PublicAResidue pub aHat A) (hT : PublicT1Residue pub (pkT1 pk))
    (hmu : PublicMu pub (muOf pk ([0, UInt8.ofNat ctx.length] ++ ctx ++ msg))) :
    ∃ sig : List UInt8, sig.length = 3309 ∧ verify 2 pk msg ctx sig = true :=
  ⟨_, sigEncode_length _ _ _ (verifyDecoded_facts _ _ _ _ _ _ _
      (mlDsa65Residue_sound_witness hsat aHat A (pkT1 pk) _ hA hT hmu)).2.2,
    mlDsa65Residue_sound_bytes hsat pk msg ctx aHat A hctx hpk hAexp hA hT hmu⟩

#assert_std_axioms mlDsa65Residue_sound_bytes mlDsa65Residue_sound_bytes_exists


/-! ## Receiver layouts for the two pinned descriptors -/

/-- `Statement::in_range` on the entries of the fixed-size arrays. The Lean
representation of the digest is a list, so check its length as well. -/
def checkStatement (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (mu : List UInt8) : Bool :=
  mu.length == 64 && (List.range kRows).all fun r =>
    (List.range 256).all fun j =>
      decide (t1 r j < 2 ^ 10) &&
        (List.range lCols).all fun s => decide (aHat r s j < q)

private theorem statement_fields {aHat : Nat → Nat → Nat → Nat} {t1 : Nat → Nat → Nat} {mu : List UInt8}
    (h : checkStatement aHat t1 mu = true) :
    mu.length = 64 ∧ ∀ r < kRows, ∀ j < 256, t1 r j < 2 ^ 10 ∧ ∀ s < lCols, aHat r s j < q := by
  simpa only [checkStatement, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] using h

/-- Coefficient form computed by `a_from_a_hat`. -/
def receiverA (aHat : Nat → Nat → Nat → Nat) (r s i : Nat) : Nat :=
  (invNtt (tab (aHat r s))).getD i 0

private theorem tab_receiverA (aHat : Nat → Nat → Nat → Nat) (r s : Nat) :
    tab (receiverA aHat r s) = invNtt (tab (aHat r s)) := by
  unfold receiverA
  generalize hx : invNtt (tab (aHat r s)) = X
  have hsize : X.size = 256 := by rw [← hx]; simp [invNtt, tab]
  apply Array.ext (by simp [tab, hsize])
  intro i hi hj
  simp [tab, Array.getD, hj]

/-- Inverse addresses of the public rows of the NTT machine. Unused
pointwise slots and non-input layers are zero. -/
def machineCell (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (row : Nat) : Nat :=
  let u := row - 4096
  let v := row - 16384
  if 4096 ≤ row ∧ u < 10752 ∧ u % 7 < 5 then aHat (u / 1792) (u % 7) (u / 7 % 256)
  else if 30208 ≤ row ∧ v / 2304 < 12 ∧ v / 256 % 9 = 0 then t1 (v / 2304 - 6) (v % 256)
  else 0

private theorem machineCell_pw (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat)
    {r s j : Nat} (hr : r < kRows) (hs : s < lCols) (hj : j < 256) :
    machineCell aHat t1 (pwAddr r j s) = aHat r s j := by
  unfold kRows at hr
  unfold lCols at hs
  let u := pwAddr r j s - 4096
  have hu : u = (r * 256 + j) * 7 + s := by unfold u pwAddr; omega
  have h : 4096 ≤ pwAddr r j s ∧ u < 10752 ∧ u % 7 < 5 := by unfold pwAddr; omega
  have hr' : u / 1792 = r := by omega
  have hs' : u % 7 = s := by omega
  have hj' : u / 7 % 256 = j := by omega
  dsimp only [u] at h hr' hs' hj'
  unfold machineCell
  dsimp only
  rw [ite_eq_left h, hr', hs', hj']

private theorem machineCell_ntt (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat)
    {r j : Nat} (hr : r < kRows) (hj : j < 256) :
    machineCell aHat t1 (nttAddr (6 + r) 0 j) = t1 r j := by
  unfold kRows at hr
  let row := nttAddr (6 + r) 0 j
  have eq : row = 16384 + ((6 + r) * 9 + 0) * 256 + j := rfl
  have h : ¬ (4096 ≤ row ∧ row - 4096 < 10752 ∧ (row - 4096) % 7 < 5) := by omega
  have ht : 30208 ≤ row ∧ (row - 16384) / 2304 < 12 ∧ (row - 16384) / 256 % 9 = 0 := by omega
  have hr' : (row - 16384) / 2304 - 6 = r := by omega
  have hj' : (row - 16384) % 256 = j := by omega
  change machineCell aHat t1 row = _
  unfold machineCell
  dsimp only
  rw [ite_eq_right h, ite_eq_left ht, hr', hj']

/-- `MlDsaCircuit::public_inputs` as a table assignment. The two variants
share the message bits. Only the residue variant computes the inverse NTT. -/
def statementColumns (residue : Bool) (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat)
    (mu : List UInt8) : TableAssignment := fun tbl col i =>
  Fp61.ofNat (
    if tbl = "kin" ∧ col = "mub" ∧ i < 512 then b2n ((mu.getD (i / 8) 0).toNat.testBit (i % 8))
    else if residue then
      if tbl = "pa" ∧ col = "a" ∧ i < 7680 then receiverA aHat (i / 1280) (i / 256 % 5) (i % 256)
      else if tbl = "pt" ∧ col = "t" ∧ i < 1536 then t1 (i / 256) (i % 256)
      else 0
    else if tbl = "m" ∧ col = "pub" then machineCell aHat t1 i else 0)

theorem statementColumns_mu {aHat : Nat → Nat → Nat → Nat} {t1 : Nat → Nat → Nat} {mu : List UInt8}
    (h : checkStatement aHat t1 mu = true) (residue : Bool) :
    PublicMu (statementColumns residue aHat t1 mu) mu :=
  ⟨(statement_fields h).1, fun n hn => by simp [statementColumns, hn]⟩

theorem statementColumns_machine {aHat : Nat → Nat → Nat → Nat} {t1 : Nat → Nat → Nat} {mu : List UInt8}
    (h : checkStatement aHat t1 mu = true) :
    PublicAHat (statementColumns false aHat t1 mu) aHat ∧ PublicT1 (statementColumns false aHat t1 mu) t1 := by
  have hrange := (statement_fields h).2
  constructor
  · intro r s j hr hs hj
    exact ⟨(hrange r hr j hj).2 s hs, by simp [statementColumns, machineCell_pw aHat t1 hr hs hj]⟩
  · intro r j hr hj
    exact ⟨(hrange r hr j hj).1, by simp [statementColumns, machineCell_ntt aHat t1 hr hj]⟩

theorem statementColumns_residue {aHat : Nat → Nat → Nat → Nat} {t1 : Nat → Nat → Nat} {mu : List UInt8}
    (h : checkStatement aHat t1 mu = true) :
    PublicAResidue (statementColumns true aHat t1 mu) aHat (receiverA aHat) ∧
    PublicT1Residue (statementColumns true aHat t1 mu) t1 := by
  have hrange := (statement_fields h).2
  constructor
  · intro r s i hr hs hi
    refine ⟨?_, ?_, ?_⟩
    · unfold receiverA invNtt
      rw [tab_getD _ hi]
      exact Nat.mod_lt _ (by decide)
    · unfold kRows at hr
      unfold lCols at hs
      have hlt : 256 * (5 * r + s) + i < 7680 := by omega
      have hd : (256 * (5 * r + s) + i) / 1280 = r := by omega
      have hs' : (256 * (5 * r + s) + i) / 256 % 5 = s := by omega
      have hm : (256 * (5 * r + s) + i) % 256 = i := by omega
      simp [statementColumns, hlt, hd, hs', hm]
    · have hx : ∀ j < 256, (tab (aHat r s)).getD j 0 < q := by
        intro j hj
        rw [tab_getD _ hj]
        exact (hrange r hr j hj).2 s hs
      rw [tab_receiverA, ntt_invNtt _ hx i hi, tab_getD _ hi]
  · intro r i hr hi
    refine ⟨(hrange r hr i hi).1, ?_⟩
    unfold kRows at hr
    have hlt : 256 * r + i < 1536 := by omega
    have hd : (256 * r + i) / 256 = r := by omega
    have hm : (256 * r + i) % 256 = i := by omega
    simp [statementColumns, hlt, hd, hm]

theorem checkedStatement_verify {aHat : Nat → Nat → Nat → Nat} {t1 : Nat → Nat → Nat} {mu : List UInt8}
    (h : checkStatement aHat t1 mu = true) {wit : TableAssignment}
    (hs : Sat mlDsa65DescriptorK (statementColumns false aHat t1 mu) wit) :
    let pub := statementColumns false aHat t1 mu
    verifyDecoded 2 aHat t1 mu (ctildeOf pub wit) (zOf pub wit) (hintOf pub wit) = true :=
  mlDsa65K_sound_witness hs _ _ _ (statementColumns_machine h).1
    (statementColumns_machine h).2 (statementColumns_mu h false)

theorem checkedStatement_residue {aHat : Nat → Nat → Nat → Nat} {t1 : Nat → Nat → Nat} {mu : List UInt8}
    (h : checkStatement aHat t1 mu = true) {wit : TableAssignment}
    (hs : SatEval mlDsa65ResidueDescriptor (statementColumns true aHat t1 mu) wit) :
    let pub := statementColumns true aHat t1 mu
    verifyDecoded 2 aHat t1 mu (ctildeOf pub wit) (zResOf pub wit) (hintOf pub wit) = true :=
  mlDsa65Residue_sound_witness hs _ _ _ _ (statementColumns_residue h).1
    (statementColumns_residue h).2 (statementColumns_mu h true)


/-- Tie the computed residue columns to a byte key, context and message. -/
theorem checkedStatement_residue_bytes (pk msg ctx : List UInt8) (aHat : Nat → Nat → Nat → Nat)
    (hctx : ctx.length ≤ 255) (hpk : pk.length = 1952) (hAexp : expandA (pk.take 32) = some aHat)
    (h : checkStatement aHat (pkT1 pk) (muOf pk ([0, UInt8.ofNat ctx.length] ++ ctx ++ msg)) = true)
    (wit : TableAssignment)
    (hs : SatEval mlDsa65ResidueDescriptor
      (statementColumns true aHat (pkT1 pk) (muOf pk ([0, UInt8.ofNat ctx.length] ++ ctx ++ msg))) wit) :
    ∃ sig : List UInt8, sig.length = 3309 ∧ verify 2 pk msg ctx sig = true :=
  mlDsa65Residue_sound_bytes_exists hs pk msg ctx aHat (receiverA aHat) hctx hpk hAexp
    (statementColumns_residue h).1 (statementColumns_residue h).2 (statementColumns_mu h true)

end Dsig.Emit.MlDsa
