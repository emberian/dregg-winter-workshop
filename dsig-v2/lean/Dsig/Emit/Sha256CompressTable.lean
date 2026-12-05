import Dsig.Emit.Sha256Words
import Dsig.Ir.IntReflect

/-!
# The `sha256_compress` table read over the integers

Groundwork for `Dsig.Emit.RealCrypto.Sound.sha256Compress_sound`: the integer value of each
emitted expression shape (`packE`, the sigma functions, `Ch`, `Maj`) on a row whose bit columns
hold bits, and what every column of the one table `round` evaluates to.
-/

namespace Dsig.Emit.RealCrypto.Sound

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect Dsig.Emit.RealCrypto Dsig.Emit.RealCrypto.Words

set_option autoImplicit false

/-! ## Integer evaluation of the emitted expression shapes -/

section Shapes
variable (e : String → Int)

theorem evalZ_sumE (xs : List EmitExpr) : evalZ e (sumE xs) = evalZAdd e xs := by
  match xs with
  | [] => simp [sumE, evalZ, evalZAdd]
  | [x] => simp [sumE, evalZAdd]
  | _ :: _ :: _ => simp [sumE, evalZ]

theorem evalZ_scaled (j : Nat) (x : EmitExpr) : evalZ e (scaled j x) = (2 : Int) ^ j * evalZ e x := by
  unfold scaled
  split
  · next h => subst h; simp
  · simp [evalZ, evalZMul]

theorem evalZAdd_map (l : List Nat) (g : Nat → EmitExpr) :
    evalZAdd e (l.map g) = (l.map fun j => evalZ e (g j)).sum := by
  induction l with
  | nil => simp [evalZAdd]
  | cons a l ih => simp [evalZAdd, ih]

theorem evalZ_wordOf (f : Nat → EmitExpr) : evalZ e (wordOf f) = wordZ fun j => evalZ e (f j) := by
  rw [wordOf, evalZ_sumE, evalZAdd_map, wordZ]
  congr 1
  exact List.map_congr_left fun j _ => evalZ_scaled e j (f j)

theorem evalZ_bitE (w : String) (j : Nat) : evalZ e (bitE w j) = e (bitCol w j) := by
  simp [bitE, evalZ]

/-- A packed word whose bit columns hold the bits `f` is `ofBits f`. -/
theorem evalZ_packE (w : String) (f : Nat → Bool) (hf : ∀ j, j < 32 → e (bitCol w j) = bz (f j)) :
    evalZ e (packE w) = (((ofBits f).toNat : Nat) : Int) := by
  rw [packE, evalZ_wordOf, ← wordZ_bz]
  exact wordZ_congr fun j hj => by rw [evalZ_bitE, hf j hj]

theorem evalZ_bigSigmaE (w : String) (r1 r2 r3 : Nat) (f : Nat → Bool)
    (hf : ∀ j, j < 32 → e (bitCol w j) = bz (f j)) :
    evalZ e (bigSigmaE w r1 r2 r3) = (((ofBits (sigBig r1 r2 r3 f)).toNat : Nat) : Int) := by
  rw [bigSigmaE, evalZ_wordOf, ← wordZ_bz]
  refine wordZ_congr fun j _ => ?_
  have := xor3_bz (f ((j + r1) % 32)) (f ((j + r2) % 32)) (f ((j + r3) % 32))
  simp only [xor3E, bitE, evalZ, evalZAdd, evalZMul, hf _ (mod32_lt _), sigBig]
  exact this

theorem evalZ_smallSigmaE (w : String) (r1 r2 s : Nat) (f : Nat → Bool)
    (hf : ∀ j, j < 32 → e (bitCol w j) = bz (f j)) :
    evalZ e (smallSigmaE w r1 r2 s) = (((ofBits (sigSmall r1 r2 s f)).toNat : Nat) : Int) := by
  rw [smallSigmaE, evalZ_wordOf, ← wordZ_bz]
  refine wordZ_congr fun j _ => ?_
  by_cases hs : j + s < 32
  · have := xor3_bz (f ((j + r1) % 32)) (f ((j + r2) % 32)) (f (j + s))
    simp only [hs, ite_true, xor3E, bitE, evalZ, evalZAdd, evalZMul, hf _ (mod32_lt _), hf _ hs,
      sigSmall, decide_true, Bool.true_and]
    exact this
  · have := xor2_bz (f ((j + r1) % 32)) (f ((j + r2) % 32))
    simp only [hs, ite_false, xor2E, bitE, evalZ, evalZAdd, evalZMul, hf _ (mod32_lt _),
      sigSmall, decide_false, Bool.false_and, Bool.xor_false]
    exact this

theorem evalZ_chE (x y z : String) (fx fy fz : Nat → Bool)
    (hx : ∀ j, j < 32 → e (bitCol x j) = bz (fx j)) (hy : ∀ j, j < 32 → e (bitCol y j) = bz (fy j))
    (hz : ∀ j, j < 32 → e (bitCol z j) = bz (fz j)) :
    evalZ e (chE x y z) = (((ofBits (chBit fx fy fz)).toNat : Nat) : Int) := by
  rw [chE, evalZ_wordOf, ← wordZ_bz]
  refine wordZ_congr fun j hj => ?_
  have := ch_bz (fx j) (fy j) (fz j)
  simp only [bitE, evalZ, evalZAdd, evalZMul, hx j hj, hy j hj, hz j hj, chBit]
  exact this

theorem evalZ_majE (x y z : String) (fx fy fz : Nat → Bool)
    (hx : ∀ j, j < 32 → e (bitCol x j) = bz (fx j)) (hy : ∀ j, j < 32 → e (bitCol y j) = bz (fy j))
    (hz : ∀ j, j < 32 → e (bitCol z j) = bz (fz j)) :
    evalZ e (majE x y z) = (((ofBits (majBit fx fy fz)).toNat : Nat) : Int) := by
  rw [majE, evalZ_wordOf, ← wordZ_bz]
  refine wordZ_congr fun j hj => ?_
  have := maj_bz (fx j) (fy j) (fz j)
  simp only [bitE, evalZ, evalZAdd, evalZMul, hx j hj, hy j hj, hz j hj, majBit]
  exact this

end Shapes

/-! ## The table -/

abbrev desc : CanonicalDescriptor := sha256CompressDescriptor

def roundT : EmitTable := { name := tbl, logRows := 7, columns := roundColumns (1 <<< 7) }

theorem find_round : desc.tables.find? (fun t => t.name == "round") = some roundT := rfl

/-- The integer environment of row `r`. -/
abbrev env (pub wit : TableAssignment) (r : Nat) : String → Int := rowZ (d := desc) pub wit roundT r

def colOf (c : String) : Option EmitColumn := roundT.columns.find? fun x => x.name == c

theorem evalCol_committed (pub wit : TableAssignment) (r : Nat) {c : String}
    (h : colOf c = some (.committed c)) :
    evalEmitColAt (d := desc) pub wit roundT r c = wit "round" c r := by
  unfold evalEmitColAt
  rw [show roundT.columns.find? (fun x => x.name == c) = some (.committed c) from h]
  rfl

theorem evalCol_pub (pub wit : TableAssignment) (r : Nat) {c : String}
    (h : colOf c = some (.pubCol c)) :
    evalEmitColAt (d := desc) pub wit roundT r c = pub "round" c r := by
  unfold evalEmitColAt
  rw [show roundT.columns.find? (fun x => x.name == c) = some (.pubCol c) from h]
  rfl

theorem evalCol_pre (pub wit : TableAssignment) (r : Nat) {c : String} {vs : List Nat}
    (h : colOf c = some (.preprocessedValues c vs)) :
    evalEmitColAt (d := desc) pub wit roundT r c = Fp61.ofNat (vs[r]?.getD 0) := by
  unfold evalEmitColAt
  rw [show roundT.columns.find? (fun x => x.name == c) = some (.preprocessedValues c vs) from h]

set_option maxRecDepth 100000 in
theorem committed_lookup :
    ((bitColumns ++ valueCols).all fun c => colOf c == some (.committed c)) = true := by decide

set_option maxRecDepth 100000 in
theorem pub_lookup :
    ((List.range 8).all fun i =>
      colOf s!"hin{i}" == some (.pubCol s!"hin{i}") && colOf s!"hout{i}" == some (.pubCol s!"hout{i}")) = true := by
  decide

theorem colOf_committed {c : String} (hc : c ∈ bitColumns ++ valueCols) :
    colOf c = some (.committed c) :=
  eq_of_beq (List.all_eq_true.mp committed_lookup c hc)

theorem rowZ_of_ofNat {pub wit : TableAssignment} {r : Nat} {c : String} {n : Nat}
    (h : evalEmitColAt (d := desc) pub wit roundT r c = Fp61.ofNat n) (hn : n < p61) :
    env pub wit r c = (n : Int) := by
  simp only [env, rowZ, h, Fp61.ofNat, Nat.mod_eq_of_lt hn]

/-! ### Preprocessed columns -/

theorem mask_get (T : Nat) (p : Nat → Bool) (r : Nat) (hr : r < T) :
    (mask T p)[r]?.getD 0 = if p r then 1 else 0 := by
  simp [mask, hr]

set_option maxRecDepth 100000 in
theorem col_i (pub wit : TableAssignment) (r : Nat) :
    evalEmitColAt (d := desc) pub wit roundT r "i" = Fp61.ofNat r := rfl

set_option maxRecDepth 100000 in
theorem colOf_rnd : colOf "rnd" = some (.preprocessedValues "rnd" (mask 128 (· < 64))) := by decide
set_option maxRecDepth 100000 in
theorem colOf_sched :
    colOf "sched" = some (.preprocessedValues "sched" (mask 128 fun r => 16 ≤ r && r < 64)) := by decide
set_option maxRecDepth 100000 in
theorem colOf_fin : colOf "fin" = some (.preprocessedValues "fin" (mask 128 (· == 64))) := by decide
set_option maxRecDepth 100000 in
theorem colOf_live : colOf "live" = some (.preprocessedValues "live" (mask 128 (· ≤ 64))) := by decide
set_option maxRecDepth 100000 in
theorem colOf_k : colOf "k" = some (.preprocessedValues "k"
    ((List.range 128).map fun r => if r < 64 then shaK.getD r 0 else 0)) := by decide
set_option maxRecDepth 100000 in
theorem colOf_pw (k : Nat) (hk : k = 2 ∨ k = 7 ∨ k = 15 ∨ k = 16) :
    colOf s!"pw{k}" = some (.preprocessedValues s!"pw{k}" (mask 128 (consumer k))) := by
  rcases hk with h | h | h | h <;> subst h <;> decide

theorem env_i (pub wit : TableAssignment) (r : Nat) (hr : r < 128) : env pub wit r "i" = (r : Int) :=
  rowZ_of_ofNat (col_i pub wit r) (by unfold p61; omega)

theorem env_mask (pub wit : TableAssignment) (r : Nat) (hr : r < 128) {c : String} {p : Nat → Bool}
    (h : colOf c = some (.preprocessedValues c (mask 128 p))) :
    env pub wit r c = if p r then 1 else 0 := by
  have h1 := evalCol_pre pub wit r h
  rw [mask_get 128 p r hr] at h1
  by_cases hp : p r
  · simp only [hp, ite_true] at h1 ⊢
    exact rowZ_of_ofNat h1 (by decide)
  · simp only [hp] at h1 ⊢
    exact rowZ_of_ofNat h1 (by decide)

theorem shaK_lt (r : Nat) (hr : r < 64) : shaK.getD r 0 < 4294967296 := by
  have h : ∀ r, r < 64 → shaK.getD r 0 < 4294967296 := by decide
  exact h r hr

theorem env_k (pub wit : TableAssignment) (r : Nat) (hr : r < 64) :
    env pub wit r "k" = ((shaK.getD r 0 : Nat) : Int) := by
  have h1 := evalCol_pre pub wit r colOf_k
  have h2 : ((List.range 128).map fun r => if r < 64 then shaK.getD r 0 else 0)[r]?.getD 0 =
      shaK.getD r 0 := by
    have : r < 128 := by omega
    simp [this, hr]
  rw [h2] at h1
  exact rowZ_of_ofNat h1 (by have := shaK_lt r hr; unfold p61; omega)

end Dsig.Emit.RealCrypto.Sound
