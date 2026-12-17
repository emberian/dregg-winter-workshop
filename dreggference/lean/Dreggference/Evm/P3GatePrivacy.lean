-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3Privacy
import Dreggference.Evm.P3GateField
import Dreggference.Evm.NativePaymentSound

/-!
Fixed-tape S03 masking in p3_native_gate.rs and its inverse, `couple` in
dreggference-p3's sampled_views_are_real_prover_outputs test. The endpoints occupy the first component of
P3Privacy.Fields and appear *after* the free coefficients in the transcript.
-/
namespace Dreggference.Evm.P3GatePrivacy
set_option autoImplicit false
open Dsig.Piop CommRingOps LawfulCommRing Dsig.BinField
open Dreggference.Evm.P3GateField Dreggference.Evm.P3Privacy

def word (a : GF2_64) : BitVec 64 := ⟨⟨a.val, a.isLt⟩⟩
def limb (w : BitVec 64) : GF2_64 := ⟨w.toNat, w.isLt⟩

def encode (x : F) : BitVec 192 :=
  (word (coeff x.val 2) ++ word (coeff x.val 1)) ++ word (coeff x.val 0)

def decode (w : BitVec 192) : F :=
  let hi := w.extractLsb' 64 128
  limbs (limb (w.extractLsb' 0 64)) (limb (hi.extractLsb' 0 64)) (limb (hi.extractLsb' 64 64))

@[simp] theorem decode_encode (x : F) : decode (encode x) = x := by
  apply induction_limbs x
  intro a b c
  simp only [decode, encode, BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]
  rfl

@[simp] theorem encode_decode (w : BitVec 192) : encode (decode w) = w := by
  change ((w.extractLsb' 64 128).extractLsb' 64 64 ++ (w.extractLsb' 64 128).extractLsb' 0 64)
    ++ w.extractLsb' 0 64 = w
  rw [BitVec.extractLsb'_append_extractLsb', BitVec.extractLsb'_append_extractLsb']

theorem encode_add (x y : F) : encode (add x y) = encode x ^^^ encode y := by
  simp only [encode, K.add_val, coeff_padd]
  rw [BitVec.xor_append, BitVec.xor_append]
  rfl

abbrev Vec (n : Nat) := Fin n → F

-- Low field first, low limb first. The width fixes the number of independent
-- mask bits even when the same codec is used for the 68 free coefficients.
def pack : {n : Nat} → Vec n → BitVec (192 * n)
  | 0, _ => 0
  | _+1, x => pack (fun i => x i.succ) ++ encode (x 0)

def unpack : {n : Nat} → BitVec (192 * n) → Vec n
  | 0, _ => Fin.elim0
  | n+1, w => Fin.cases (decode (w.extractLsb' 0 192)) (unpack (w.extractLsb' 192 (192*n)))

variable {n : Nat}

@[simp] theorem unpack_pack (x : Vec n) : unpack (pack x) = x := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [pack, unpack, BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right,
      decode_encode, ih]
    funext i
    cases i using Fin.cases <;> rfl

@[simp] theorem pack_unpack (w : BitVec (192*n)) : pack (unpack w) = w := by
  induction n with
  | zero => ext i hi; omega
  | succ n ih =>
    rw [unpack, pack]
    simp only [Fin.cases_succ, Fin.cases_zero, ih, encode_decode]
    exact BitVec.extractLsb'_append_extractLsb'

theorem pack_add (x y : Vec n) : pack (fun i => add (x i) (y i)) = pack x ^^^ pack y := by
  induction n with
  | zero => ext i hi; omega
  | succ n ih =>
    rw [pack, pack, pack, BitVec.xor_append, encode_add]
    exact congrArg (· ++ _) (ih (fun i => x i.succ) (fun i => y i.succ))

def factor (t : F) := mul t (add one t)

theorem factor_eq (t : F) : factor t = add (mul t t) t := by
  rw [factor, left_distrib, mul_one, add_comm]

theorem factor_ne {t : F} (h₀ : t ≠ zero) (h₁ : t ≠ one) : factor t ≠ zero := by
  apply LawfulIntegralDomain.mul_ne_zero h₀
  intro h
  apply h₁
  have e := congrArg (add one) h
  rwa [← add_assoc, two, zero_add, add_zero] at e

def endpoints (t : F) (plain masks : Vec 3) : Vec 3 :=
  fun j => add (plain j) (mul (factor t) (masks j))

def recover (t : F) (plain target : Vec 3) : Vec 3 :=
  fun j => mul (inverse (factor t)) (add (plain j) (target j))

variable {t : F} (h₀ : t ≠ zero) (h₁ : t ≠ one) {k : Nat}
include h₀ h₁ in
theorem recover_endpoints (plain masks : Vec 3) :
    recover t plain (endpoints t plain masks) = masks := by
  have inv : mul (factor t) (inverse (factor t)) = one :=
    LawfulField.mul_inv_cancel _ (factor_ne h₀ h₁)
  funext j
  rw [recover, endpoints, ← add_assoc, two, zero_add, ← mul_assoc, mul_comm (inverse _), inv, one_mul]

include h₀ h₁ in
theorem endpoints_recover (plain target : Vec 3) :
    endpoints t plain (recover t plain target) = target := by
  have inv : mul (factor t) (inverse (factor t)) = one :=
    LawfulField.mul_inv_cancel _ (factor_ne h₀ h₁)
  funext j
  rw [endpoints, recover, ← mul_assoc, inv, one_mul, ← add_assoc, two, zero_add]

/-- At a fixed challenge tape, the `k` unblinded coefficients (S03:
5 + 21*3 = 68 over 22 gate variables; ExitP: 5 + 19*3 = 62 over 20) may
depend arbitrarily on the three endpoint masks. -/
def gate (h₀ : t ≠ zero) (h₁ : t ≠ one) (plain : Vec 3) (messages : Vec 3 → Vec k) :
    Gate (192*3) (192*k) where
  forward w := pack (endpoints t plain (unpack w))
  back w := pack (recover t plain (unpack w))
  left w := by rw [unpack_pack, recover_endpoints h₀ h₁, pack_unpack]
  right w := by rw [unpack_pack, endpoints_recover h₀ h₁, pack_unpack]
  shift w := pack (messages (unpack w))

variable (plain : Vec 3) (messages : Vec 3 → Vec k)

theorem gate_send (mu : Vec 3) (masks : Vec k) :
    (gate h₀ h₁ plain messages).send (pack mu, pack masks) =
      (pack (endpoints t plain mu), pack (fun i => add (messages mu i) (masks i))) := by
  simp only [Gate.send, gate, unpack_pack, pack_add]
  rw [BitVec.xor_comm]

theorem match_gates (target : Vec 3) (msg : Vec k) :
    let mu := recover t plain target
    (gate h₀ h₁ plain messages).send
      (pack mu, pack (fun i => add (messages mu i) (msg i))) = (pack target, pack msg) := by
  dsimp only
  rw [gate_send, endpoints_recover h₀ h₁]
  simp only [← add_assoc, two, zero_add]

open Dreggference.Evm.NativePaymentSound Dsig.Piop.Twist

def triple (x : F × F × F) : Vec 3 :=
  fun j => if j.val = 0 then x.1 else if j.val = 1 then x.2.1 else x.2.2

def unmasked (P : Program F) (z : Nat → F) (u : List F) : Vec 3 :=
  let g := P.gates (logical z)
  triple (mle (fun i => (g i).1) u, mle (fun i => (g i).2.1) u, mle (fun i => (g i).2.2) u)

def readings (x : Endpoint F) : Vec 3 := triple (x.a, x.b, x.c)

/-- The three fields before the gamma/eta challenges in the existing
interactive soundness statement. The fourth reading is inferred separately. -/
theorem actual_endpoints (P : Program F) (z : Nat → F) (ts : List F) :
    readings (actual P z (t :: ts)) =
      endpoints t (unmasked P z (t :: ts)) (triple (P.mu (logical z))) := by
  funext j
  simp only [endpoints, factor_eq, unmasked, readings, actual, List.headD_cons, triple]
  split <;> first | rfl | split <;> rfl

theorem gate_actual (P : Program F) (z : Nat → F) (ts : List F) :
    (gate h₀ h₁ (unmasked P z (t :: ts)) messages).forward (pack (triple (P.mu (logical z)))) =
      pack (readings (actual P z (t :: ts))) := by
  simp only [gate, unpack_pack, actual_endpoints]

/-- The endpoint permutation and coefficient translations are discharged.
The separate linear opening and free wiring conditions still belong to Maps. -/
theorem exact_view {b v h q : Nat} (d : Maps b v h q)
    (offset : Fields (192*3) (192*k) → BitVec v)
    {O : Type} (observe : View (192*3) (192*k) h q → O)
    (coins : List (Coins (192*3) (192*k) b v q)) (distinct : coins.Nodup)
    (full : ∀ r, r ∈ coins) :
    List.Perm (coins.map (observe ∘ real (gate h₀ h₁ plain messages) d offset))
      (coins.map (observe ∘ sim d)) :=
  P3Privacy.exact _ d offset observe coins distinct full

/-- In prove_rows, dense inserts each shift after folding the first
four coordinates. The remaining low-variable folds preserve the shift.
This works at any split, including the S03 split of four and eighteen. -/
theorem dense_endpoints (rows : Fin 3 → Nat → F) (mu : Vec 3) (front rest : List F) :
    (fun j => mle (fun i => add (foldAll (rows j) (t :: front) i)
      (mul (factor t) (mu j))) rest) =
    endpoints t (fun j => mle (rows j) ((t :: front) ++ rest)) mu := by
  funext j
  rw [mle_add, mle_const, endpoints]
  simp only [mle, foldAll_append]

/-- The gate projection is uniform even before specifying any opening
or wiring maps. This statement includes both the messages and endpoints. -/
theorem gate_uniform (coins : List (Fields (192*3) (192*k))) (distinct : coins.Nodup)
    (full : ∀ r, r ∈ coins) :
    List.Perm (coins.map (gate h₀ h₁ plain messages).send) coins := by
  let a := gate h₀ h₁ plain messages
  have nd : (coins.map a.send).Nodup := by
    apply List.Pairwise.map _ _ distinct
    intro x y hxy eq
    apply hxy
    simpa only [Gate.undo_send] using congrArg a.undo eq
  rw [List.perm_ext_iff_of_nodup nd distinct]
  intro r
  exact ⟨fun _ => full r,fun _ => List.mem_map.mpr ⟨_,full _,a.send_undo r⟩⟩

/-- At either excluded challenge every endpoint mask gives the same
three readings. The rejection in prove_rows is essential here. -/
theorem boolean_collapse (bad : t = zero ∨ t = one) (mu : Vec 3) :
    endpoints t plain mu = plain := by
  have vanishes : factor t = zero := by
    rcases bad with h | h
    · rw [factor, h, zero_mul]
    · rw [factor, h, two, mul_zero]
  funext j
  rw [endpoints, vanishes, zero_mul, add_zero]

-- A specification of all independent mask bits. Never materialize the list.
private def splitBits (m n : Nat) (x : Fin (2^(n+m))) : Fields m n :=
  let w : BitVec (n+m) := ⟨x⟩
  (w.extractLsb' 0 m, w.extractLsb' m n)

noncomputable def uniforms (m n : Nat) : List (Fields m n) :=
  (List.finRange (2^(n+m))).map (splitBits m n)

theorem uniforms_distinct (m n : Nat) : (uniforms m n).Nodup := by
  apply List.Pairwise.map _ _ (List.nodup_finRange _)
  intro x y hxy eq
  apply hxy
  have e := congrArg (fun p : Fields m n => p.2 ++ p.1) eq
  simp only [splitBits, BitVec.extractLsb'_append_extractLsb'] at e
  exact congrArg BitVec.toFin e

theorem uniforms_full {m n : Nat} (r : Fields m n) : r ∈ uniforms m n := by
  refine List.mem_map.mpr ⟨(r.2 ++ r.1).toFin, List.mem_finRange _, ?_⟩
  change ((r.2 ++ r.1).extractLsb' 0 m, (r.2 ++ r.1).extractLsb' m n) = r
  rw [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]

theorem s03_uniform :
    List.Perm ((uniforms (192*3) (192*k)).map (gate h₀ h₁ plain messages).send)
      (uniforms (192*3) (192*k)) :=
  gate_uniform h₀ h₁ plain messages _ (uniforms_distinct _ _) uniforms_full

end Dreggference.Evm.P3GatePrivacy
#print axioms Dreggference.Evm.P3GatePrivacy.match_gates
#print axioms Dreggference.Evm.P3GatePrivacy.gate_actual
#print axioms Dreggference.Evm.P3GatePrivacy.exact_view
#print axioms Dreggference.Evm.P3GatePrivacy.s03_uniform
#print axioms Dreggference.Evm.P3GatePrivacy.dense_endpoints
