-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Keys
import SolanaLift.Cpi.Kept
import Svm.Proof.EpochRewardsSysvar

/-!
# How long the results of the runtime's arithmetic are

A function of the runtime that computes on a curve, a pairing or a sysvar writes its result where the caller says, after it has asked whether there is room for so many bytes. Here: the results have that many.
-/

set_option autoImplicit false

namespace SolanaLift.Ran
open Svm Svm.Sys SolanaLift.Layout SolanaLift.Layout.Alike

open Lean Elab Tactic Meta in
/-- `reveal "a.b"`: unfold the definition that is private to its module and whose name is `a.b`. -/
elab "reveal " n:str h:(Parser.Tactic.location)? : tactic => do
  let want := n.getString.toName
  let env ← getEnv
  let some full := env.constants.map₁.fold (init := none) (fun r (k : Name) _ => if privateToUserName? k == some want then some k else r) | throwError "reveal: no {want}"
  evalTactic (← `(tactic| unfold $(mkIdent full) $[$h]?))

theorem num_size (b : Bool) (n v : Nat) : (Bytes.encodeNat b n v).size = n := by
  unfold Bytes.encodeNat; split
  · exact be_size n v
  · exact le_size n v

theorem reverse_size (b : ByteArray) : (ByteArray.mk b.data.reverse).size = b.size := Array.size_reverse

theorem swap_size (b : ByteArray) {n k : Nat} (h : b.size = n * k) (k0 : 0 < k) : (Crypto.Bls12381.swapChunks b k).size = n * k := by
  unfold Crypto.Bls12381.swapChunks
  rw [h, Nat.mul_div_cancel _ k0]
  have go : ∀ m, m ≤ n → ((List.range m).foldl (init := ByteArray.empty) fun acc i => acc ++ ByteArray.mk (b.extract (k * i) (k * i + k)).data.reverse).size = m * k := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have : (m + 1) * k ≤ n * k := Nat.mul_le_mul_right _ hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ByteArray.size_append, ih (by omega), reverse_size, ByteArray.size_extract, h]
      rw [Nat.add_mul] at this ⊢
      rw [Nat.mul_comm k m]; omega
  exact go n (Nat.le_refl _)

/-- The results of a curve's operations are points as they are written for it. -/
structure Sized (g : CurveGroup) : Prop where
  op : ∀ o l r b, g.applyOp o l r = some b → b.size = g.pointSize
  msm : ∀ m, g.msm = some m → m.identity.size = g.pointSize ∧ ∀ s p n b, m.run s p n = some b → b.size = g.pointSize
  dec : ∀ d, g.decompress = some d → ∀ x b, d.run x = some b → b.size = g.pointSize

theorem bls1_size (p : Crypto.Bls12381.G1) (be : Bool) : (Crypto.Bls12381.g1Out p be).size = 96 := by
  unfold Crypto.Bls12381.g1Out Crypto.Bls12381.g1Ser
  reveal "Svm.Crypto.Bls12381.byteOrder"
  have s : (Crypto.Bls12381.g1Ser p).size = 96 := by
    unfold Crypto.Bls12381.g1Ser
    reveal "Svm.Crypto.Bls12381.serialize"
    reveal "Svm.Crypto.Bls12381.g1Encoding"
    cases p with
    | none => simp [Path.zeros_size, Bytes.size_mk]
    | some q => simp [Crypto.Bls12381.be48, be_size]
  unfold Crypto.Bls12381.g1Ser at s
  split
  · exact s
  · exact swap_size _ (n := 2) (k := 48) s (by decide)

theorem bls2_size (p : Crypto.Bls12381.G2) (be : Bool) : (Crypto.Bls12381.g2Out p be).size = 192 := by
  unfold Crypto.Bls12381.g2Out Crypto.Bls12381.g2Ser
  reveal "Svm.Crypto.Bls12381.byteOrder"
  have s : (Crypto.Bls12381.g2Ser p).size = 192 := by
    unfold Crypto.Bls12381.g2Ser
    reveal "Svm.Crypto.Bls12381.serialize"
    reveal "Svm.Crypto.Bls12381.g2Encoding"
    cases p with
    | none => simp [Path.zeros_size, Bytes.size_mk]
    | some q => simp [Crypto.Bls12381.fp2Ser, Crypto.Bls12381.be48, be_size]
  unfold Crypto.Bls12381.g2Ser at s
  split
  · exact s
  · exact swap_size _ (n := 2) (k := 96) s (by decide)

theorem bls1_dec {x b : ByteArray} {be : Bool} (h : Crypto.Bls12381.g1Decompress x be = some b) : b.size = 96 := by
  unfold Crypto.Bls12381.g1Decompress at h
  reveal "Svm.Crypto.Bls12381.decompress" at h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  rw [← Option.some.inj h]; exact bls1_size p be

theorem bls2_dec {x b : ByteArray} {be : Bool} (h : Crypto.Bls12381.g2Decompress x be = some b) : b.size = 192 := by
  unfold Crypto.Bls12381.g2Decompress at h
  reveal "Svm.Crypto.Bls12381.decompress" at h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  rw [← Option.some.inj h]; exact bls2_size p be

theorem r1_size (p : Crypto.Secp256r1.Pt) (be : Bool) : (Crypto.Secp256r1.pointOut p be).size = 64 := by
  unfold Crypto.Secp256r1.pointOut
  split
  · exact Path.zeros_size _
  · simp [Crypto.Secp256r1.natOut, num_size]

theorem r1_msm {s p b : ByteArray} {n : Nat} {be : Bool} (h : Crypto.Secp256r1.msm s p n be = some b) : b.size = 64 := by
  unfold Crypto.Secp256r1.msm at h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
  rw [← Option.some.inj h]; exact r1_size _ be

theorem r1_dec {a b : ByteArray} {be : Bool} (h : Crypto.Secp256r1.decompress a be = some b) : b.size = 64 := by
  unfold Crypto.Secp256r1.decompress at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, -, h⟩ := Option.bind_eq_some_iff.1 h
  rw [← Option.some.inj h]; exact r1_size _ be

theorem r1_op {o : GroupOp} {l r b : ByteArray} {be : Bool} (h : (match o with | .add => Crypto.Secp256r1.add l r be | .sub => Crypto.Secp256r1.sub l r be | .mul => Crypto.Secp256r1.mul l r be) = some b) : b.size = 64 := by
  cases o <;> dsimp only at h
  · unfold Crypto.Secp256r1.add at h
    obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.1 h
    rw [← Option.some.inj h]; exact r1_size _ be
  · unfold Crypto.Secp256r1.sub at h
    obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.1 h
    rw [← Option.some.inj h]; exact r1_size _ be
  · unfold Crypto.Secp256r1.mul at h
    obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.1 h
    rw [← Option.some.inj h]; exact r1_size _ be

theorem ed_size (p : Crypto.Ed25519.Point) : (Crypto.Ed25519.compress p).size = 32 := le_size _ _
theorem ris_size (p : Crypto.Ed25519.Point) : (Crypto.Ed25519.Ristretto.encode p).size = 32 := le_size _ _

/-- **Every curve that there is.** -/
theorem group_sized {id : Nat} {s s' : SysState} {g : CurveGroup} (h : Cpi.exec (Sys.curveGroup id) s = (.ok g, s')) : Sized g := by
  unfold Sys.curveGroup at h
  cases hc : Curve.decode id with
  | none => rw [hc] at h; cases h
  | some curve =>
  rw [hc] at h
  dsimp only at h
  have two : ∀ {α : Type} {x : Option α} {f : α → Option ByteArray} {b : ByteArray}, x.bind f = some b → ∃ a, f a = some b := fun h => by
    obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.1 h; exact ⟨a, h⟩
  cases curve with
  | edwards =>
    dsimp only at h
    split at h
    case h_2 => cases h
    rename_i hx
    reveal "Svm.Sys.Curve.group?" at hx
    reveal "Svm.Sys.group25519" at hx
    cases hx; cases h
    refine ⟨fun o l r b h => ?_, fun m h => ?_, fun _ h => by cases h⟩
    · cases o <;> dsimp only at h <;> (obtain ⟨p, h⟩ := two h; obtain ⟨q, h⟩ := two h; rw [← Option.some.inj h]; exact ed_size _)
    · have h := Option.some.inj h
      subst h
      dsimp only
      refine ⟨by first | exact le_size _ _ | exact Path.zeros_size _, fun s p n b h => ?_⟩
      reveal "Svm.Sys.msm25519" at h
      obtain ⟨p, h⟩ := two h; obtain ⟨q, h⟩ := two h; rw [← Option.some.inj h]; exact ed_size _
  | ristretto =>
    dsimp only at h
    split at h
    case h_2 => cases h
    rename_i hx
    reveal "Svm.Sys.Curve.group?" at hx
    reveal "Svm.Sys.group25519" at hx
    cases hx; cases h
    refine ⟨fun o l r b h => ?_, fun m h => ?_, fun _ h => by cases h⟩
    · cases o <;> dsimp only at h <;> (obtain ⟨p, h⟩ := two h; obtain ⟨q, h⟩ := two h; rw [← Option.some.inj h]; exact ris_size _)
    · have h := Option.some.inj h
      subst h
      dsimp only
      refine ⟨by first | exact le_size _ _ | exact Path.zeros_size _, fun s p n b h => ?_⟩
      reveal "Svm.Sys.msm25519" at h
      obtain ⟨p, h⟩ := two h; obtain ⟨q, h⟩ := two h; rw [← Option.some.inj h]; exact ris_size _
  | blsPairing be =>
    dsimp only at h
    split at h
    · rename_i hx; reveal "Svm.Sys.Curve.group?" at hx; cases hx
    · cases h
  | blsG1 be =>
    dsimp only at h
    split at h
    case h_2 => cases h
    rename_i hx
    reveal "Svm.Sys.Curve.group?" at hx
    cases hx; cases h
    refine ⟨fun o l r b h => ?_, (fun _ h => by cases h), fun d h => ?_⟩
    · cases o <;> (obtain ⟨p, h⟩ := two h; obtain ⟨q, h⟩ := two h; cases h; exact bls1_size _ _)
    · cases h; exact fun x b h => bls1_dec h
  | blsG2 be =>
    dsimp only at h
    split at h
    case h_2 => cases h
    rename_i hx
    reveal "Svm.Sys.Curve.group?" at hx
    cases hx; cases h
    refine ⟨fun o l r b h => ?_, (fun _ h => by cases h), fun d h => ?_⟩
    · cases o <;> (obtain ⟨p, h⟩ := two h; obtain ⟨q, h⟩ := two h; cases h; exact bls2_size _ _)
    · cases h; exact fun x b h => bls2_dec h
  | secp256r1 be =>
    obtain ⟨c, s₁, -, h⟩ := SolanaLift.Cpi.Kept.ok_bind h
    split at h
    · obtain ⟨_, _, h, -⟩ := SolanaLift.Cpi.Kept.ok_bind h; cases h
    split at h
    case h_2 => cases h
    rename_i hx
    reveal "Svm.Sys.Curve.group?" at hx
    cases hx; cases h
    refine ⟨fun o l r b h => r1_op h, fun m h => ?_, fun d h => ?_⟩
    · cases h; exact ⟨Path.zeros_size _, fun s p n b h => r1_msm h⟩
    · cases h; exact fun x b h => r1_dec h

/-! ## The other results -/

theorem pairs_size {a b x : ByteArray} {n : Nat} {be : Bool} (h : Crypto.Bls12381.pairingMap a b n be = some x) : x.size = 576 := by
  unfold Crypto.Bls12381.pairingMap at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨ps, -, h⟩ := Option.bind_eq_some_iff.1 h
  rw [← Option.some.inj h]
  have go : ∀ (f : ByteArray → ByteArray) (hf : ∀ x, (f x).size = x.size) (l : List ByteArray), (∀ x ∈ l, x.size = 48) → ∀ acc : ByteArray, (l.foldl (fun acc x => acc ++ f x) acc).size = acc.size + 48 * l.length := by
    intro f hf l
    induction l with
    | nil => intro _ acc; rfl
    | cons x l ih => intro h acc; rw [List.foldl_cons, ih (fun y m => h y (List.mem_cons_of_mem _ m)), ByteArray.size_append, hf, h x (List.mem_cons_self ..), List.length_cons]; omega
  split
  · refine (go id (fun _ => rfl) _ (fun x m => ?_) _).trans (by simp)
    simp only [List.mem_reverse, List.mem_map] at m
    obtain ⟨_, _, rfl⟩ := m; exact be_size _ _
  · refine (go (fun x => ⟨x.data.reverse⟩) reverse_size _ (fun x m => ?_) _).trans (by simp)
    simp only [List.mem_map] at m
    obtain ⟨_, _, rfl⟩ := m; exact be_size _ _

theorem rewards_size {s : EpochRewardsSysvar} (h : s.parentBlockhash.size = 32) : s.encodeVm.size = EpochRewardsSysvar.vmByteSize := by
  unfold EpochRewardsSysvar.encodeVm
  rw [ByteArray.size_append, EpochRewardsSysvar.encode_layout]
  simp only [ByteArray.size_append, le_size, h, Path.zeros_size, Bytes.size_mk]
  rfl

theorem bn1_size (p : Crypto.Bn254.G1) (be : Bool) : (Bn.g1Bytes p be).size = 64 := by
  unfold Bn.g1Bytes
  reveal "Svm.Sys.Bn.serialize"
  reveal "Svm.Sys.Bn.g1Encoding"
  split
  · exact Path.zeros_size _
  · simp only [ByteArray.size_append, Bn.ofNat, num_size]

theorem fp2_size (x : Crypto.Bn254.Fp2) (be : Bool) : (Bn.fp2Bytes x be).size = 64 := by
  unfold Bn.fp2Bytes; dsimp only; split <;> simp only [ByteArray.size_append, Bn.ofNat, num_size]

theorem bn2_size (p : Crypto.Bn254.G2) (be : Bool) : (Bn.g2Bytes p be).size = 128 := by
  unfold Bn.g2Bytes
  reveal "Svm.Sys.Bn.serialize"
  reveal "Svm.Sys.Bn.g2Encoding"
  split
  · exact Path.zeros_size _
  · simp only [ByteArray.size_append, fp2_size]

theorem flag_size (b : ByteArray) (be : Bool) (n : Nat) : (Bn.withFlag b be n).size = b.size := by
  unfold Bn.withFlag; exact ByteArray.size_set! ..

section
variable {x b : ByteArray} {be : Bool}

theorem bn_g1Add (h : Bn.g1Add x be = some b) : b.size = 64 := by
  unfold Bn.g1Add at h; dsimp only at h
  split at h
  · cases h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.1 h
  rw [← Option.some.inj h]; exact bn1_size _ _
theorem bn_g1Mul (h : Bn.g1Mul x be = some b) : b.size = 64 := by
  unfold Bn.g1Mul at h; dsimp only at h
  split at h
  · cases h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
  rw [← Option.some.inj h]; exact bn1_size _ _
theorem bn_g2Add (h : Bn.g2Add x be = some b) : b.size = 128 := by
  unfold Bn.g2Add at h; dsimp only at h
  split at h
  · cases h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.1 h
  rw [← Option.some.inj h]; exact bn2_size _ _
theorem bn_g2Mul (h : Bn.g2Mul x be = some b) : b.size = 128 := by
  unfold Bn.g2Mul at h; dsimp only at h
  split at h
  · cases h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
  rw [← Option.some.inj h]; exact bn2_size _ _
theorem bn_pairing (h : Bn.pairing x be = some b) : b.size = 32 := by
  unfold Bn.pairing at h; dsimp only at h
  split at h
  · cases h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
  rw [← Option.some.inj h]; exact num_size _ _ _
theorem bn_g1Compress (h : Bn.g1Compress x be = some b) : b.size = 32 := by
  unfold Bn.g1Compress at h
  reveal "Svm.Sys.Bn.compress" at h
  reveal "Svm.Sys.Bn.g1Encoding" at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases p with
  | none => rw [← Option.some.inj h, flag_size]; exact Path.zeros_size _
  | some p =>
    have h := Option.some.inj h
    rw [← h]
    split
    · rw [flag_size]; exact num_size _ _ _
    · exact num_size _ _ _
theorem bn_g2Compress (h : Bn.g2Compress x be = some b) : b.size = 64 := by
  unfold Bn.g2Compress at h
  reveal "Svm.Sys.Bn.compress" at h
  reveal "Svm.Sys.Bn.g2Encoding" at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases p with
  | none => rw [← Option.some.inj h, flag_size]; exact Path.zeros_size _
  | some p =>
    have h := Option.some.inj h
    rw [← h]
    split
    · rw [flag_size]; exact fp2_size _ _
    · exact fp2_size _ _
theorem bn_g1Decompress (h : Bn.g1Decompress x be = some b) : b.size = 64 := by
  unfold Bn.g1Decompress at h
  reveal "Svm.Sys.Bn.decompress" at h
  reveal "Svm.Sys.Bn.g1Encoding" at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · rw [← Option.some.inj h]; exact Path.zeros_size _
  obtain ⟨⟨p, i, n⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · rw [← Option.some.inj h]; exact Path.zeros_size _
  obtain ⟨y, -, h⟩ := Option.bind_eq_some_iff.1 h
  rw [← Option.some.inj h]; simp only [ByteArray.size_append, Bn.ofNat, num_size]
theorem bn_g2Decompress (h : Bn.g2Decompress x be = some b) : b.size = 128 := by
  unfold Bn.g2Decompress at h
  reveal "Svm.Sys.Bn.decompress" at h
  reveal "Svm.Sys.Bn.g2Encoding" at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · rw [← Option.some.inj h]; exact Path.zeros_size _
  obtain ⟨⟨p, i, n⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · rw [← Option.some.inj h]; exact Path.zeros_size _
  obtain ⟨y, -, h⟩ := Option.bind_eq_some_iff.1 h
  rw [← Option.some.inj h]; simp only [ByteArray.size_append, fp2_size]
end

#assert_std_axioms group_sized pairs_size rewards_size
end SolanaLift.Ran
