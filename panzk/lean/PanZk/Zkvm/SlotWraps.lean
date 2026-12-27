-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SlotRecovery
import PanZk.Bushel.SuccinctOpening
import PanZk.WitnessedCall.RecordPoly
import Dsig.Crypto.SmallWoodField
import PanZk.Pool.FlowSilentHandover
import Dsig.Tooth

/-! Slot encryption at the coefficient interface of solana_squared/slot_encrypt/cipher.rs.
The samples, XOFs, AAD hash and derived key are deterministic inputs. A wire vector here
contains the unsigned symbols after unpacking. The error test is on the difference of the
two inner products including compression and flooding, before the final bit decision.
It is a correctness radius, not a claim about how often sampling stays inside it. -/

namespace PanZk.Zkvm.SlotEncryption.Wraps
open Dsig.Piop CommRingOps LawfulCommRing Dsig.BinField
open Dsig.Crypto.SmallWood.Field16 (F word)
open PanZk.Bushel.SuccinctOpening (compress1 compress1_exact_recovery)
open PanZk.Bushel.ConstructionS (reconcileSeal reconcileOpenB2C1 reconcile_B2_C1_exact_recovery)
open PanZk.WitnessedCall
set_option autoImplicit false

private theorem stream_len (k n : Bytes) : ∀ a c, (chacha20Stream k n a c).length = a * 64
  | 0, _ => rfl
  | a + 1, c => by
    rw [chacha20Stream, List.length_append, RecordBook.chacha20Block_length, stream_len k n a]
    omega

private def mix (m s : Bytes) : Bytes := (m.zip s).map fun p => p.1 ^^^ p.2

private theorem mix_twice : ∀ m s : Bytes, m.length ≤ s.length → mix (mix m s) s = m
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    change ((x ^^^ y) ^^^ y) :: mix (mix xs ys) ys = x :: xs
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, mix_twice xs ys (by simpa using h)]

theorem body_reads (k n aad m : Bytes) : aeadOpen k n aad (aeadSeal k n aad m) = some m := by
  have len : (chacha20Xor k n m).length = m.length := by
    rw [chacha20Xor, List.length_map, List.length_zip, stream_len, Nat.min_eq_left (by omega)]
  have inv : chacha20Xor k n (chacha20Xor k n m) = m := by
    rw [chacha20Xor, len]
    exact mix_twice m _ (by rw [stream_len]; omega)
  have tag : (aeadTag k n aad (chacha20Xor k n m)).length = 16 :=
    RecordBook.leBytes_length _ _
  simp only [aeadOpen, aeadSeal, List.length_append, tag, Nat.add_sub_cancel,
    Nat.not_lt_of_ge (Nat.le_add_left 16 _), ↓reduceIte, List.take_left, List.drop_left, inv]

/-- GF(2^16) with the wire's X^16 + X^12 + X^3 + X + 1. -/
def bits (x : F) (h : Fin 16) : Bool := GF2.toBool (x.val[h.val]'(by
  have he : x.val.length = 16 := x.property
  omega))

def packWord (b : Fin 16 → Bool) : F :=
  ⟨List.ofFn fun h => GF2.ofBool (b h), by rw [List.length_ofFn]; rfl⟩

theorem pack_bits (x : F) : packWord (bits x) = x := by
  apply K.ext
  have hl : x.val.length = 16 := x.property
  apply List.ext_getElem
  · simp [packWord, hl]
  · intro i hi hi'
    simp only [packWord, List.getElem_ofFn, bits, GF2.ofBool_toBool]

theorem word_inj {x y : Nat} (hx : x < 65536) (hy : y < 65536) (h : word x = word y) : x = y :=
  Words.toKN_inj 0x100b (show 0 < 16 by decide) hx hy h

variable {n t k w : Nat}

def layout (n t : Nat) (pos : 0 < t) (enough : t ≤ n) (size : n + t < 65536) :
    Packed.Layout F n t where
  point j := word (n + j + 1)
  member i := word (i + 1)
  positive := pos
  enough := enough
  points := by
    intro i j hi hj he
    have := word_inj (by omega) (by omega) he
    omega
  members := by
    intro i j hi hj he
    have := word_inj (by omega) (by omega) he
    omega

abbrev Vec (k : Nat) := Fin k → Fin 256 → Int
abbrev Mat (k : Nat) := Fin k → Vec k

/-- Coefficient h of the sum of products modulo X^256 + 1 (ring.rs::inner). -/
def dot (a b : Vec k) (h : Nat) : Int :=
  (List.ofFn fun j => (List.ofFn fun i : Fin 256 =>
    a j i * (if i.val ≤ h then b j ⟨(h - i.val) % 256, by omega⟩
      else -b j ⟨(256 + h - i.val) % 256, by omega⟩)).sum).sum

def compress (q scale : Nat) (x : Int) :=
  (((x % (q : Int)).toNat * scale + q / 2) / q) % scale

/-- slot_encrypt::wire rounds ties to even. -/
def expand (q scale v : Nat) : Int :=
  ((v * q + scale / 2 - 1 + ((v * q / scale) % 2)) / scale : Nat)

def first (q scale : Nat) (a : Mat k) (r e : Vec k) : Vec k :=
  fun j h => compress q scale (dot (a j) r h + e j h)

def project (q scale : Nat) (c z : Vec k) : Nat → Int :=
  dot (fun j h => expand q scale (c j h).toNat) z

def center (q : Nat) (v : Int) : Int :=
  (v + ↑(q / 2)) % (q : Int) - ↑(q / 2)

theorem center_mod (q : Nat) (x d : Int) :
    (d + center q (x - d)) % (q : Int) = x % (q : Int) := by
  unfold center
  rw [← Int.add_sub_assoc, Int.sub_emod, Int.add_emod, Int.emod_emod,
    ← Int.add_emod, ← Int.sub_emod]
  congr 1
  omega

def encode (M : Nat) (b : Bool) : Int := ↑(2 * M * b.toNat)
def close (M : Nat) (d : Int) : Bool := decide (-((M - 1 : Nat) : Int) ≤ d ∧ d ≤ (M : Int))

theorem decode_bit {M : Nat} (hm : 1 ≤ M) (b : Bool) (x : Int)
    (err : close M (center (4*M+1) (x - encode M b)) = true) :
    decide (compress1 (4*M+1) x = 1) = b := by
  obtain ⟨lo, hi⟩ := of_decide_eq_true err
  have r := compress1_exact_recovery (b := b.toNat) hm (by cases b <;> simp) lo hi
  change compress1 _ (encode M b + _) = _ at r
  unfold compress1 at r ⊢
  rw [center_mod] at r
  rw [r]
  cases b <;> rfl

abbrev Row (w : Nat) := Fin w → F
abbrev BitRow (w : Nat) := Fin w → Fin 16 → Bool
abbrev Symbols (w : Nat) := Fin w → Fin 16 → Nat

def sendBits (M : Nat) (x : Nat → Int) (b : BitRow w) : Symbols w :=
  fun j h => compress (4*M+1) 4 (x (16*j.val+h.val) + encode M (b j h))

def residual (M : Nat) (y : Nat → Int) (v : Symbols w) (j : Fin w) (h : Fin 16) :=
  expand (4*M+1) 4 (v j h) - y (16*j.val+h.val)

def takeBits (M : Nat) (y : Nat → Int) (v : Symbols w) : BitRow w :=
  fun j h => decide (compress1 (4*M+1) (residual M y v j h) = 1)

/-- Numerical check on the two-bit symbols before taking any one-bit decision. -/
def bitMargin (M : Nat) (x y : Nat → Int) (b : BitRow w) : Bool :=
  let v := sendBits M x b
  (List.finRange w).all fun j => (List.finRange 16).all fun h =>
    close M (center (4*M+1) (residual M y v j h - encode M (b j h)))

theorem take_send {M : Nat} (hm : 1 ≤ M) (x y : Nat → Int) (b : BitRow w)
    (margin : bitMargin M x y b = true) : takeBits M y (sendBits M x b) = b := by
  simp only [bitMargin, List.all_eq_true] at margin
  exact funext fun j => funext fun h =>
    decode_bit hm _ _ (margin j (List.mem_finRange j) h (List.mem_finRange h))

abbrev Chunks := Fin 64 → Nat

def chunks (q : Nat) (x : Nat → Int) (d : Fin 64 → Fin 8) (h : Fin 64) :=
  reconcileSeal q 2 1 ((x (4*h.val) % (q : Int)).toNat) (d h).val

def unpack (q : Nat) (y : Nat → Int) (hint : Chunks) : Chunks :=
  fun h => reconcileOpenB2C1 q ((y (4*h.val) % (q : Int)).toNat) (hint h)

def compactMargin (q : Nat) (x y : Nat → Int) : Bool :=
  (List.finRange 64).all fun h =>
    let e := center q (y (4*h.val) - x (4*h.val))
    decide (-((q : Int) - 7) ≤ 16*e ∧ 16*e ≤ (q : Int) - 7)

theorem unpack_chunks {q : Nat} (hq : 17 ≤ q) (x y : Nat → Int) (d : Fin 64 → Fin 8)
    (margin : compactMargin q x y = true) :
    unpack q y (fun h => (chunks q x d h).2) = fun h => (chunks q x d h).1 := by
  funext h
  let a := x (4*h.val)
  have hp : (0 : Int) < q := by omega
  have hp' := Int.emod_nonneg a (Int.ne_of_gt hp)
  have hx : (a % (q : Int)).toNat < q := by
    have := Int.emod_lt_of_pos a hp
    omega
  have ⟨lo, hi⟩ := of_decide_eq_true (List.all_eq_true.mp margin h (List.mem_finRange h))
  have r := reconcile_B2_C1_exact_recovery hq hx (d h).isLt lo hi
  dsimp only at r
  rw [Int.toNat_of_nonneg hp', Int.add_emod, Int.emod_emod, ← Int.add_emod, center_mod] at r
  exact r

/-- The direct modes wrap the share itself. Rom48 wraps 128 seed bits.
RomCompact uses a one-bit hint at each fourth coefficient. -/
inductive Encoding where
  | direct | rom48 | compact

structure Coins (k w : Nat) where
  r : Vec k
  e : Vec k
  flood : Nat → Nat → Int
  seed : Nat → BitRow 8
  dither : Nat → Fin 64 → Fin 8

structure Setup (k w : Nat) where
  M : Nat
  large : 4 ≤ M
  du : Nat
  matrix : Mat k
  publicKey : Nat → Vec k
  mode : Encoding
  mask48 : Nat → BitRow 8 → Row w
  maskCompact : Nat → Chunks → Row w

inductive Wrap (w : Nat) where
  | direct : Symbols w → Wrap w
  | rom48 : Symbols 8 → Row w → Wrap w
  | compact : Chunks → Row w → Wrap w

variable (s : Setup k w)
def Setup.q := 4*s.M+1
def Setup.scale := 2^(s.du + match s.mode with | .compact => 1 | _ => 0)
def c1 (c : Coins k w) := first s.q s.scale s.matrix c.r c.e
def sender (c : Coins k w) (i h : Nat) : Int :=
  dot (s.publicKey i) c.r h + c.flood i h

def wrap (c : Coins k w) (i : Nat) (a : Row w) : Wrap w :=
  let x := sender s c i
  match s.mode with
  | .direct => .direct (sendBits s.M x fun j => bits (a j))
  | .rom48 => .rom48 (sendBits s.M x (c.seed i)) (fun j => sub (a j) (s.mask48 i (c.seed i) j))
  | .compact =>
    let v := chunks s.q x (c.dither i)
    .compact (fun h => (v h).2) (fun j => sub (a j) (s.maskCompact i (fun h => (v h).1) j))

def unwrap (u : Vec k) (i : Nat) (z : Vec k) (v : Wrap w) : Row w :=
  let y := project s.q s.scale u z
  match v with
  | .direct b => fun j => packWord (takeBits s.M y b j)
  | .rom48 b m => fun j => add (m j) (s.mask48 i (takeBits s.M y b) j)
  | .compact b m => fun j => add (m j) (s.maskCompact i (unpack s.q y b) j)

def margin (c : Coins k w) (i : Nat) (z : Vec k) (a : Row w) : Bool :=
  let x := sender s c i
  let y := project s.q s.scale (c1 s c) z
  match s.mode with
  | .direct => bitMargin s.M x y fun j => bits (a j)
  | .rom48 => bitMargin s.M x y (c.seed i)
  | .compact => compactMargin s.q x y

theorem unwrap_wrap (c : Coins k w) (i : Nat) (z : Vec k) (a : Row w)
    (ok : margin s c i z a = true) : unwrap s (c1 s c) i z (wrap s c i a) = a := by
  have hm : 1 ≤ s.M := Nat.le_trans (by decide) s.large
  have hq : 17 ≤ s.q := by have := s.large; unfold Setup.q; omega
  cases e : s.mode <;> simp only [margin, wrap, unwrap, e] at ok ⊢
  · rw [take_send hm _ _ _ ok]
    exact funext fun j => pack_bits _
  · rw [take_send hm _ _ _ ok]
    exact funext fun j => sub_add_cancel _ _
  · rw [unpack_chunks hq _ _ _ ok]
    exact funext fun j => sub_add_cancel _ _

/-- Committee::checked tests both z and u - Aᵀz, including releases other
than the registered party's own choice. -/
def authentic (i : Nat) (z : Vec k) : Bool :=
  (List.finRange k).all fun j => (List.finRange 256).all fun h =>
    let az := dot (fun l => s.matrix l j) z h
    let d := center s.q (s.publicKey i j h - az)
    decide (-4 ≤ z j h ∧ z j h ≤ 4 ∧ -4 ≤ d ∧ d ≤ 4)

set_option maxHeartbeats 1200000

/-! The same cancellation is needed for the two encodings. Work over the integers until
the last reduction, so a coefficient bound can be used on either side of the product. -/

namespace Coeff

abbrev Poly := Fin 256 → Int
abbrev Index := Fin 256

private def total {n : Nat} (f : Fin n → Int) := (List.ofFn f).sum

private theorem congrSum {m : Nat} {f g : Fin m → Int} (e : ∀ i, f i = g i) :
    total f = total g := congrArg total (funext e)

private theorem plusSum {m : Nat} (f g : Fin m → Int) :
    total (fun i => f i + g i) = total f + total g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have r := ih (fun i => f i.succ) (fun i => g i.succ)
    unfold total at r ⊢
    rw [List.ofFn_succ, List.sum_cons, List.ofFn_succ (f := f), List.ofFn_succ (f := g), List.sum_cons, List.sum_cons, r]
    omega

private theorem mulSum {m : Nat} (a : Int) (f : Fin m → Int) :
    total (fun i => a * f i) = a * total f := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    have r := ih (fun i => f i.succ)
    unfold total at r ⊢
    rw [List.ofFn_succ, List.sum_cons, List.ofFn_succ (f := f), List.sum_cons, r, Int.mul_add]

private theorem zeroSum (m : Nat) : total (fun _ : Fin m => 0) = 0 := by
  simpa using mulSum 0 (fun _ : Fin m => 0)

private theorem swapSum {m n : Nat} (f : Fin m → Fin n → Int) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  induction m with
  | zero =>
    have z (g : Fin 0 → Int) : total g = 0 := rfl
    simp only [z, zeroSum]
  | succ m ih =>
    have step (g : Fin (m+1) → Int) : total g = g 0 + total (fun i => g i.succ) := by
      unfold total; rw [List.ofFn_succ, List.sum_cons]
    rw [step, ih (fun i => f i.succ), ← plusSum]
    exact congrSum fun j => (step (fun i => f i j)).symm

private theorem modSum {m : Nat} {f g : Fin m → Int} (q : Int)
    (e : ∀ i, f i % q = g i % q) : total f % q = total g % q := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have r := ih (f := fun i => f i.succ) (g := fun i => g i.succ) (fun i => e _)
    unfold total at r ⊢
    rw [List.ofFn_succ (f := f), List.ofFn_succ (f := g), List.sum_cons, List.sum_cons, Int.add_emod, e, r, ← Int.add_emod]

private def idx (h i : Index) : Index :=
  if p : i.val ≤ h.val then ⟨h.val-i.val, by omega⟩ else ⟨256+h.val-i.val, by omega⟩

private theorem idx_val (h i : Index) : (idx h i).val =
    if i.val ≤ h.val then h.val-i.val else 256+h.val-i.val := by
  unfold idx; split <;> rfl

private theorem twice (h i : Index) : idx h (idx h i) = i := by
  apply Fin.ext
  simp only [idx_val]
  repeat' split
  all_goals omega

private def shift (i : Index) (a : Poly) (h : Index) : Int :=
  if i.val ≤ h.val then a (idx h i) else -a (idx h i)

private def prod (a b : Poly) (h : Index) : Int := total fun i => a i * shift i b h

private theorem prod_comm (a b : Poly) : prod a b = prod b a := by
  funext h
  have perm (f : Poly) : total (fun i => f (idx h i)) = total f := by
    have e := PanZk.Pool.FlowSilentHandover.sumFinInt_perm f (idx h) (idx h) (twice h) (twice h)
    simpa only [PanZk.Pool.FlowSilentHandover.sumFinInt, List.finRange, List.map_ofFn,
      Function.comp_def, id_eq, total] using e
  unfold prod
  rw [← perm (fun i => b i * shift i a h)]
  apply congrSum
  intro i
  have eq : (idx h i).val ≤ h.val ↔ i.val ≤ h.val := by rw [idx_val]; split <;> omega
  simp only [shift, twice, eq]
  split <;> simp only [Int.mul_neg, Int.neg_mul, Int.mul_comm]

private theorem shifts (i j : Index) (a : Poly) (h : Index) :
    shift i (shift j a) h = shift j (shift i a) h := by
  have eq : idx (idx h i) j = idx (idx h j) i := by
    apply Fin.ext
    simp only [idx_val]
    repeat' split
    all_goals omega
  have leh (x : Index) : (idx h x).val = (if x.val ≤ h.val then h.val-x.val else 256+h.val-x.val) := by
    unfold idx; split <;> rfl
  simp only [shift, eq, leh]
  repeat' split
  all_goals first | rfl | simp only [Int.neg_neg] | omega
  all_goals omega

private theorem shiftTotal {m : Nat} (i : Index) (f : Fin m → Poly) (h : Index) :
    shift i (fun j => total fun k => f k j) h = total (fun k => shift i (f k) h) := by
  unfold shift
  split
  · rename_i e; simp only [ite_eq_left e]
  · rename_i e
    simp only [ite_eq_right e]
    simpa only [Int.neg_one_mul] using (mulSum (-1) (fun k => f k (idx h i))).symm

private theorem shiftProd (i : Index) (a b : Poly) (h : Index) :
    shift i (prod a b) h = total fun j => a j * shift i (shift j b) h := by
  unfold prod
  rw [shiftTotal i (fun j t => a j * shift j b t)]
  apply congrSum
  intro j
  unfold shift
  split <;> simp_all only [Int.mul_neg]

private theorem prod_left (a b c : Poly) (h : Index) :
    prod a (prod b c) h = prod b (prod a c) h := by
  change total (fun i => a i * shift i (prod b c) h) = total (fun j => b j * shift j (prod a c) h)
  simp only [shiftProd, ← mulSum]
  rw [swapSum (fun i j => a i * (b j * shift i (shift j c) h))]
  exact congrSum fun j => congrSum fun i => by rw [shifts, Int.mul_left_comm]

private theorem atFin (a b : Vec k) (h : Index) :
    dot a b h = total fun j => prod (a j) (b j) h := by
  unfold dot
  apply congrSum
  intro j
  unfold prod
  apply congrSum
  intro i
  unfold shift idx
  by_cases e : i.val ≤ h.val
  · simp only [e, ↓reduceIte, ↓reduceDIte, Nat.mod_eq_of_lt (show h.val-i.val < 256 by omega)]
  · simp only [e, ↓reduceIte, ↓reduceDIte, Nat.mod_eq_of_lt (show 256+h.val-i.val < 256 by omega)]

theorem commute (a b : Vec k) (h : Index) : dot a b h = dot b a h := by
  rw [atFin, atFin]
  exact congrSum fun i => congrFun (prod_comm _ _) h

def mv (A : Mat k) (r : Vec k) : Vec k := fun j h => dot (A j) r h
def tr (A : Mat k) : Mat k := fun j l => A l j

private theorem distribute {m : Nat} (a : Poly) (f : Fin m → Poly) (h : Index) :
    prod a (fun j => total (fun i => f i j)) h = total fun i => prod a (f i) h := by
  unfold prod
  simp only [shiftTotal, ← mulSum]
  exact swapSum (fun j i => a j * shift j (f i) h)

theorem adjoint (A : Mat k) (r z : Vec k) (h : Index) :
    dot (mv A r) z h = dot (mv (tr A) z) r h := by
  rw [commute _ z h, commute _ r h, atFin, atFin]
  have em (B : Mat k) (u : Vec k) (i : Fin k) :
      mv B u i = fun l => total (fun j => prod (B i j) (u j) l) :=
    funext fun l => atFin _ _ l
  simp only [em, distribute, tr]
  rw [swapSum (fun i j => prod (z i) (prod (A i j) (r j)) h)]
  refine congrSum fun j => congrSum fun i => ?_
  rw [prod_comm (A i j) (r j), prod_comm (A i j) (z i), prod_left]

def err (q : Nat) (a b : Vec k) : Vec k := fun j i => center q (a j i - b j i)

private theorem splitDot (q : Nat) (a b z : Vec k) (h : Index) :
    dot a z h % (q : Int) = (dot b z h + dot (err q a b) z h) % (q : Int) := by
  rw [atFin, atFin, atFin, ← plusSum]
  apply modSum
  intro j
  unfold prod
  rw [← plusSum]
  apply modSum
  intro i
  unfold err
  rw [← Int.add_mul, Int.mul_emod, Int.mul_emod (b j i + _), center_mod]

/-- Cancellation for arbitrary unpacked first components and registered keys. -/
theorem cancel (q : Nat) (A : Mat k) (r z pk u : Vec k) (h : Index) :
    (dot pk r h - dot u z h) % (q : Int) =
      (dot (err q pk (mv (tr A) z)) r h - dot (err q u (mv A r)) z h) % (q : Int) := by
  rw [Int.sub_emod, splitDot q pk (mv (tr A) z), splitDot q u (mv A r), adjoint A r z h,
    ← Int.sub_emod]
  congr 1; omega

def norm (a : Vec k) : Nat :=
  (List.ofFn fun j => (List.ofFn fun i => (a j i).natAbs).sum).sum

private theorem sum_bound {m : Nat} (f : Fin m → Int) (v : Fin m → Nat) (b : Nat)
    (le : ∀ i, (f i).natAbs ≤ b * v i) : (total f).natAbs ≤ b * (List.ofFn v).sum := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    have t := ih (fun i => f i.succ) (fun i => v i.succ) (fun i => le i.succ)
    have a := le 0
    unfold total at t ⊢
    rw [List.ofFn_succ (f := f), List.ofFn_succ (f := v), List.sum_cons, List.sum_cons, Nat.mul_add]
    omega

theorem dot_bound (a b : Vec k) (B : Nat) (hb : ∀ j i, (b j i).natAbs ≤ B) (h : Index) :
    (dot a b h).natAbs ≤ B * norm a := by
  rw [atFin]
  unfold norm
  apply sum_bound
  intro j
  unfold prod
  apply sum_bound
  intro i
  have le : (shift i (b j) h).natAbs ≤ B := by
    unfold shift; split <;> simpa using hb j (idx h i)
  rw [Int.natAbs_mul, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ le

theorem center_small {q : Nat} {x y : Int} (e : x % (q : Int) = y % (q : Int))
    (lo : -((q / 2 : Nat) : Int) ≤ y) (hi : y < ((q - q / 2 : Nat) : Int)) : center q x = y := by
  unfold center
  rw [Int.add_emod, e, ← Int.add_emod, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem zero_norm (k : Nat) : norm (k := k) (fun _ _ => 0) = 0 := by
  have z (n : Nat) : (List.ofFn fun _ : Fin n => (0 : Nat)).sum = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.ofFn_succ, List.sum_cons, ih, Nat.zero_add]
  simp only [norm, Int.natAbs_zero, z]

theorem dot_zero (a : Vec k) (h : Index) : dot (fun _ _ => 0) a h = 0 := by
  rw [atFin]
  simp only [prod, Int.zero_mul, zeroSum]

end Coeff

open Coeff

/-- Parameters selected by Setup::with_rank and adaptive::c1_bits.
The width limits the last direct bit to a coefficient of the polynomial. -/
def Shipped : Prop :=
  (s.M = 8387584 ∨ s.M = 16776192 ∨ s.M = 33544192) ∧
  ((k = 5 ∧ s.du = 13) ∨ (k = 4 ∧ s.du = 12)) ∧ w ≤ 16

def expandedFirst (c : Coins k w) : Vec k :=
  fun j h => expand s.q s.scale (c1 s c j h).toNat

/-- A sufficient test on the sender alone. The effective first error includes e₁
and the rounding of A r + e₁ at the actual c₁ precision. The Rust sampler adds
one noise term to the second component, called flood here. -/
def ShortCoins (c : Coins k w) (i : Nat) : Prop :=
  ∀ h : Fin 256, 4 * (norm c.r + norm (err s.q (expandedFirst s c) (mv s.matrix c.r))) +
    (c.flood i h).natAbs ≤ match s.mode with
      | .compact => (s.q - 7) / 16
      | _ => (s.M - 1) - (s.M + 1) / 2

private theorem symbol_round {M : Nat} (size : M = 8387584 ∨ M = 16776192 ∨ M = 33544192)
    (x : Int) :
    (center (4*M+1) (expand (4*M+1) 4 (compress (4*M+1) 4 x) - x)).natAbs ≤ (M+1)/2 := by
  let q := 4*M+1
  let t := x % (q : Int)
  have pos : 0 < (q : Int) := by unfold q; omega
  have lo : 0 ≤ t := Int.emod_nonneg _ (by omega)
  have hi : t < (q : Int) := Int.emod_lt_of_pos _ pos
  have sub (v : Int) : center q (v - x) = center q (v - t) := by
    unfold center t
    rw [Int.add_emod, Int.add_emod (v - x % _), Int.sub_emod_emod]
  change (center q (expand q 4 (compress q 4 x) - x)).natAbs ≤ _
  rw [sub]
  change (center q (expand q 4 (((t.toNat * 4 + q / 2) / q) % 4) - t)).natAbs ≤ _
  generalize h : (t.toNat * 4 + q / 2) / q = z
  have hz : z ≤ 4 := by unfold q at *; rcases size with rfl | rfl | rfl <;> omega
  have zs : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
  unfold center expand
  unfold q at *
  rcases zs with rfl | rfl | rfl | rfl | rfl <;>
    rcases size with rfl | rfl | rfl <;> omega

private theorem bits_short {M : Nat} (size : M = 8387584 ∨ M = 16776192 ∨ M = 33544192)
    (x y : Nat → Int) (b : BitRow w) (hw : w ≤ 16)
    (small : ∀ h : Fin 256, (center (4*M+1) (x h - y h)).natAbs ≤ (M-1)-(M+1)/2) :
    bitMargin M x y b = true := by
  simp only [bitMargin, List.all_eq_true]
  intro j _ h _
  let n : Fin 256 := ⟨16*j.val+h.val, by omega⟩
  let v := x n + encode M (b j h)
  let q := 4*M+1
  let a := expand q 4 (compress q 4 v)
  let e := center q (a - v)
  let d := center q (x n - y n)
  have he : e.natAbs ≤ (M+1)/2 := symbol_round size v
  have hd : d.natAbs ≤ (M-1)-(M+1)/2 := small n
  have sum : (a - y n - encode M (b j h)) % (q : Int) = (e + d) % (q : Int) := by
    have ce : a % (q : Int) = (v + e) % (q : Int) := (center_mod q a v).symm
    have cd : x n % (q : Int) = (y n + d) % (q : Int) := (center_mod q (x n) (y n)).symm
    rw [show a - y n - encode M (b j h) = a - (y n + encode M (b j h)) by omega,
      Int.sub_emod, ce, ← Int.sub_emod]
    rw [show v + e - (y n + encode M (b j h)) = e + (x n - y n) by unfold v; omega,
      Int.add_emod, Int.sub_emod (x n), cd, ← Int.sub_emod (y n + d), show y n + d - y n = d by omega,
      ← Int.add_emod]
  have bound : 4 ≤ M := by omega
  change close M (center q (a - y n - encode M (b j h))) = true
  rw [center_small sum (by unfold q; omega) (by unfold q; omega)]
  exact decide_eq_true (by omega)

theorem margin_of_short (c : Coins k w) (i : Nat) (z : Vec k) (a : Row w)
    (ship : Shipped s) (key : authentic s i z = true) (short : ShortCoins s c i) :
    margin s c i z a = true := by
  have bounds (j : Fin k) (l : Fin 256) : (z j l).natAbs ≤ 4 ∧
      (err s.q (s.publicKey i) (mv (tr s.matrix) z) j l).natAbs ≤ 4 := by
    simp only [authentic, List.all_eq_true] at key
    have h := of_decide_eq_true (key j (List.mem_finRange _) l (List.mem_finRange _))
    change (z j l).natAbs ≤ 4 ∧ (center s.q (s.publicKey i j l - dot (fun b => s.matrix b j) z l)).natAbs ≤ 4
    omega
  let x := sender s c i
  let y := project s.q s.scale (c1 s c) z
  have small (h : Fin 256) : (center s.q (x h - y h)).natAbs ≤
      match s.mode with
      | .compact => (s.q - 7) / 16
      | _ => (s.M - 1) - (s.M + 1) / 2 := by
    let ep := err s.q (s.publicKey i) (mv (tr s.matrix) z)
    let eu := err s.q (expandedFirst s c) (mv s.matrix c.r)
    let d := dot ep c.r h - dot eu z h + c.flood i h
    have eq : (x h - y h) % (s.q : Int) = d % (s.q : Int) := by
      change (dot (s.publicKey i) c.r h + c.flood i h - dot (expandedFirst s c) z h) % _ = _
      rw [show dot (s.publicKey i) c.r h + c.flood i h - dot (expandedFirst s c) z h =
        dot (s.publicKey i) c.r h - dot (expandedFirst s c) z h + c.flood i h by omega,
        Int.add_emod, cancel s.q s.matrix c.r z _ _ h, ← Int.add_emod]
    have hp := dot_bound c.r ep 4 (fun j l => (bounds j l).2) h
    rw [commute c.r ep] at hp
    have hu := dot_bound eu z 4 (fun j l => (bounds j l).1) h
    have hn : d.natAbs ≤ 4 * (norm c.r + norm eu) + (c.flood i h).natAbs := by unfold d; omega
    have hs := Nat.le_trans hn (short h)
    have hm : d.natAbs ≤ s.M := by
      have qeq : s.q = 4*s.M+1 := rfl
      cases mode : s.mode <;> simp only [mode] at hs <;> omega
    rw [center_small eq (by unfold Setup.q; omega) (by unfold Setup.q; omega)]
    exact hs
  cases mode : s.mode <;> simp only [margin, mode] <;> simp only [mode] at small
  · exact bits_short ship.1 x y _ ship.2.2 small
  · exact bits_short ship.1 x y _ (by decide) small
  · simp only [compactMargin, List.all_eq_true]
    intro h _
    let l : Fin 256 := ⟨4*h.val, by omega⟩
    let d := center s.q (x l - y l)
    have hd : d.natAbs ≤ (s.q - 7) / 16 := small l
    have hq : 17 ≤ s.q := by have := s.large; unfold Setup.q; omega
    have eq : (y l - x l) % (s.q : Int) = (-d) % (s.q : Int) := by
      have a : x l % (s.q : Int) = (y l + d) % (s.q : Int) := (center_mod s.q _ _).symm
      rw [Int.sub_emod, a, ← Int.sub_emod]
      congr 1; omega
    apply decide_eq_true
    change -((s.q : Int)-7) ≤ 16*center s.q (y l - x l) ∧ 16*center s.q (y l - x l) ≤ (s.q : Int)-7
    rw [center_small eq (by omega) (by omega)]
    omega

abbrev Header (k w : Nat) := Vec k × List (Wrap w)
abbrev Tape (w d : Nat) := Fin w → Packed.Tape F d
abbrev Release (k : Nat) := Nat × Vec k

/-- At width w the first d rows are the tape. Ramp and Exact128 use d=t.
RomCompact uses (w,d)=(1,16), Rom48 (8,2), expanding the rest by XOF. -/
structure Block (n t k w d : Nat) where
  positive : 0 < t
  enough : t ≤ n
  fits : n + t < 65536
  rows : d ≤ t
  setup : Setup k w
  extra : Tape w d → Fin w → Nat → F
  coins : Tape w d → Coins k w
  key : Tape w d → Bytes
  aad : Header k w → Bytes

namespace Block
variable {d : Nat} (B : Block n t k w d)

def points := layout n t B.positive B.enough B.fits
def expandTape (τ : Tape w d) : Tape w t :=
  fun j r => if hr : r.val < d then τ j ⟨r.val, hr⟩ else B.extra τ j r.val

def shares (τ : Tape w d) (i : Nat) : Row w :=
  fun j => Packed.share B.points (B.expandTape τ j) i

def header (τ : Tape w d) : Header k w :=
  (c1 B.setup (B.coins τ), (List.range n).map fun i => wrap B.setup (B.coins τ) i (B.shares τ i))

def readSeat (hd : Header k w) (r : Release k) : Row w :=
  unwrap B.setup hd.1 r.1 r.2 (hd.2.getD r.1 (.direct fun _ _ => 0))

def reconstruct (rs : List (Release k)) (hd : Header k w) : Tape w d :=
  fun j r => Packed.recover B.points (rs.map Prod.fst)
    (fun i => B.readSeat hd (rs.getD i (0, fun _ _ => 0)) j) (Fin.castLE B.rows r)

def cipher : Cipher (Tape w d) Bytes (Header k w × Bytes) (Release k) where
  t := t
  valid rs := decide ((rs.map Prod.fst).Nodup ∧
    ∀ r ∈ rs, r.1 < n ∧ authentic B.setup r.1 r.2 = true)
  encrypt τ m :=
    let hd := B.header τ
    (hd, aeadSeal (B.key τ) (List.replicate 12 0) (B.aad hd) m)
  read τ c := aeadOpen (B.key τ) (List.replicate 12 0) (B.aad c.1) c.2
  tapeOf rs c := some (B.reconstruct rs c.1)

theorem reads : Reads B.cipher :=
  fun τ m => body_reads (B.key τ) _ (B.aad (B.header τ)) m

/-- A single run needs the error bound only at the supplied releases. -/
theorem reconstruct_header (τ : Tape w d) (rs : List (Release k))
    (len : rs.length = t) (ok : B.cipher.valid rs = true)
    (bound : ∀ r ∈ rs, margin B.setup (B.coins τ) r.1 r.2 (B.shares τ r.1) = true) :
    B.reconstruct rs (B.header τ) = τ := by
  obtain ⟨nd, valid⟩ := of_decide_eq_true ok
  have seat : ∀ r ∈ rs, B.readSeat (B.header τ) r = B.shares τ r.1 := by
    intro r hr
    have lt := (valid r hr).1
    simp only [readSeat, header, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range lt, Option.map_some, Option.getD_some]
    exact unwrap_wrap _ _ _ _ _ (bound r hr)
  funext j r
  unfold reconstruct
  rw [Packed.recover_eq B.points (B.expandTape τ j) _ _ (by simp [len]) nd]
  · simp [expandTape, r.isLt]
  · intro i hi
    obtain ⟨r', hr, rfl⟩ := List.mem_map.mp hi
    exact (valid r' hr).1
  · intro i hi
    have il : i < rs.length := by omega
    simp [List.getD_eq_getElem?_getD, il, seat _ (List.getElem_mem il), shares]

theorem recovers_of_margin
    (bound : ∀ τ i z, i < n → authentic B.setup i z = true →
      margin B.setup (B.coins τ) i z (B.shares τ i) = true) :
    Recovers B.cipher := by
  intro rs τ m len good
  obtain ⟨_, valid⟩ := of_decide_eq_true good
  exact congrArg some (B.reconstruct_header τ rs len good
    fun r hr => bound τ _ _ (valid r hr).1 (valid r hr).2)

theorem recovers (ship : Shipped B.setup)
    (short : ∀ τ i, i < n → ShortCoins B.setup (B.coins τ) i) : Recovers B.cipher :=
  B.recovers_of_margin fun τ i _z hi key =>
    margin_of_short _ _ _ _ _ ship key (short τ i hi)

theorem opens [DecidableEq (Header k w × Bytes)]
    (ship : Shipped B.setup) (short : ∀ τ i, i < n → ShortCoins B.setup (B.coins τ) i)
    {rs : List (Release k)} (len : rs.length = t) (good : B.cipher.valid rs = true)
    (τ : Tape w d) (m : Bytes) :
    B.cipher.openK rs (B.cipher.encrypt τ m) = some (τ, m) :=
  openK_seal (B.recovers ship short) B.reads len good

/-- A tape whose wraps satisfy the per-seat decoding margin for every authentic release key. -/
def GoodTape (τ : Tape w d) : Prop :=
  ∀ i z, i < n → authentic B.setup i z = true →
    margin B.setup (B.coins τ) i z (B.shares τ i) = true

/-- A tape whose wraps satisfy the decoding margin against a fixed roster of release keys. -/
def GoodForKeys (keys : Nat → Vec k) (τ : Tape w d) : Prop :=
  ∀ i, i < n → margin B.setup (B.coins τ) i (keys i) (B.shares τ i) = true

section GoodDraw
open scoped Classical

/-- The block cipher restricted to good tapes: recovery holds unconditionally here, while
`WrapTail` bounds the probability that a random draw fails the margin. -/
noncomputable def goodCipher :
    Cipher { τ : Tape w d // B.GoodTape τ } Bytes (Header k w × Bytes) (Release k) where
  t := t
  valid := B.cipher.valid
  encrypt τ m := B.cipher.encrypt τ.val m
  read τ c := B.cipher.read τ.val c
  tapeOf rs c :=
    let τ := B.reconstruct rs c.1
    if h : B.GoodTape τ then some ⟨τ, h⟩ else none

theorem goodCipher_reads : Reads B.goodCipher :=
  fun τ m => B.reads τ.val m

theorem goodCipher_recovers : Recovers B.goodCipher := by
  intro rs τ m len good
  obtain ⟨_, valid⟩ := of_decide_eq_true good
  have hr : B.reconstruct rs (B.header τ.val) = τ.val :=
    B.reconstruct_header τ.val rs len good fun r hr =>
      τ.property r.1 r.2 (valid r hr).1 (valid r hr).2
  change (if h : B.GoodTape (B.reconstruct rs (B.header τ.val)) then
    some ⟨B.reconstruct rs (B.header τ.val), h⟩ else none) = some τ
  rw [hr, dite_eq_left τ.property]

theorem goodCipher_opens [DecidableEq (Header k w × Bytes)]
    {rs : List (Release k)} (len : rs.length = t) (good : B.goodCipher.valid rs = true)
    (τ : { τ : Tape w d // B.GoodTape τ }) (m : Bytes) :
    B.goodCipher.openK rs (B.goodCipher.encrypt τ m) = some (τ, m) :=
  openK_seal B.goodCipher_recovers B.goodCipher_reads len good

theorem goodCipher_honest_never_voided [DecidableEq (Header k w × Bytes)]
    {cts : List (Nat × (Header k w × Bytes))}
    {part : KeyPart { τ : Tape w d // B.GoodTape τ } (Release k)}
    (h : checkKeyPart B.goodCipher cts part = true)
    {o : Nat × (Header k w × Bytes)} {e : Entry { τ : Tape w d // B.GoodTape τ }}
    (hp : (o, e) ∈ cts.zip part.entries)
    {τ : { τ : Tape w d // B.GoodTape τ }} {m : Bytes}
    (ho : o.2 = B.goodCipher.encrypt τ m) : e.isVoid = false :=
  honest_never_voided B.goodCipher_recovers B.goodCipher_reads h hp ho

theorem openK_of_good [DecidableEq (Header k w × Bytes)]
    {rs : List (Release k)} (len : rs.length = t) (ok : B.cipher.valid rs = true)
    {τ : Tape w d} (good : B.GoodTape τ) (m : Bytes) :
    B.cipher.openK rs (B.cipher.encrypt τ m) = some (τ, m) := by
  obtain ⟨_, valid⟩ := of_decide_eq_true ok
  have hrec : B.cipher.tapeOf rs (B.cipher.encrypt τ m) = some τ :=
    congrArg some (B.reconstruct_header τ rs len ok fun r hr =>
      good r.1 r.2 (valid r hr).1 (valid r hr).2)
  have hreopen : B.cipher.reopen (B.cipher.encrypt τ m) τ = some m := by
    unfold Cipher.reopen
    rw [B.reads τ m]
    show (if B.cipher.encrypt τ m = B.cipher.encrypt τ m then some m else none) = some m
    rw [ite_eq_left rfl]
  unfold Cipher.openK
  rw [hrec]
  show (B.cipher.reopen (B.cipher.encrypt τ m) τ).map (fun m => (τ, m)) = some (τ, m)
  rw [hreopen]; rfl

theorem honest_good_never_voided [DecidableEq (Header k w × Bytes)]
    {cts : List (Nat × (Header k w × Bytes))} {part : KeyPart (Tape w d) (Release k)}
    (h : checkKeyPart B.cipher cts part = true)
    {o : Nat × (Header k w × Bytes)} {e : Entry (Tape w d)}
    (hp : (o, e) ∈ cts.zip part.entries)
    {τ : Tape w d} (good : B.GoodTape τ) {m : Bytes}
    (ho : o.2 = B.cipher.encrypt τ m) : e.isVoid = false := by
  have A := accepts_of_check h
  cases e with
  | opened _ _ => rfl
  | void tk =>
    obtain ⟨rs, hrs, hnone⟩ := A.void o tk hp
    obtain ⟨_, hlen, hval⟩ := A.keys_some rs hrs
    rw [ho, B.openK_of_good hlen hval good m] at hnone
    cases hnone

theorem openK_of_goodForKeys [DecidableEq (Header k w × Bytes)]
    {keys : Nat → Vec k} {rs : List (Release k)} (len : rs.length = t)
    (ok : B.cipher.valid rs = true) (hrel : ∀ r ∈ rs, r.2 = keys r.1)
    {τ : Tape w d} (good : B.GoodForKeys keys τ) (m : Bytes) :
    B.cipher.openK rs (B.cipher.encrypt τ m) = some (τ, m) := by
  obtain ⟨_, valid⟩ := of_decide_eq_true ok
  have hrec : B.cipher.tapeOf rs (B.cipher.encrypt τ m) = some τ :=
    congrArg some (B.reconstruct_header τ rs len ok fun r hr => by
      rw [hrel r hr]; exact good r.1 (valid r hr).1)
  have hreopen : B.cipher.reopen (B.cipher.encrypt τ m) τ = some m := by
    unfold Cipher.reopen
    rw [B.reads τ m]
    show (if B.cipher.encrypt τ m = B.cipher.encrypt τ m then some m else none) = some m
    rw [ite_eq_left rfl]
  unfold Cipher.openK
  rw [hrec]
  show (B.cipher.reopen (B.cipher.encrypt τ m) τ).map (fun m => (τ, m)) = some (τ, m)
  rw [hreopen]; rfl

/-- The block cipher restricted to tapes that are good for a fixed registered key roster `keys`
and to valid releases from that roster. `WrapTail.slot_honest_block_goodForKeys_failure_le`
directly bounds the failure probability of the exact same `GoodForKeys` predicate over honest
`Setup::register` 4-ternary key draws. -/
noncomputable def goodForKeysCipher (keys : Nat → Vec k) :
    Cipher { τ : Tape w d // B.GoodForKeys keys τ } Bytes (Header k w × Bytes) (Release k) where
  t := t
  valid rs := decide ((rs.map Prod.fst).Nodup ∧
    ∀ r ∈ rs, r.1 < n ∧ authentic B.setup r.1 r.2 = true ∧ r.2 = keys r.1)
  encrypt τ m := B.cipher.encrypt τ.val m
  read τ c := B.cipher.read τ.val c
  tapeOf rs c :=
    let τ := B.reconstruct rs c.1
    if h : B.GoodForKeys keys τ then some ⟨τ, h⟩ else none

theorem goodForKeysCipher_reads (keys : Nat → Vec k) : Reads (B.goodForKeysCipher keys) :=
  fun τ m => B.reads τ.val m

theorem goodForKeysCipher_recovers (keys : Nat → Vec k) : Recovers (B.goodForKeysCipher keys) := by
  intro rs τ m len good
  obtain ⟨nd, valid⟩ := of_decide_eq_true good
  have ok : B.cipher.valid rs = true :=
    decide_eq_true ⟨nd, fun r hr => ⟨(valid r hr).1, (valid r hr).2.1⟩⟩
  have hr : B.reconstruct rs (B.header τ.val) = τ.val :=
    B.reconstruct_header τ.val rs len ok fun r hr => by
      rw [(valid r hr).2.2]; exact τ.property r.1 (valid r hr).1
  change (if h : B.GoodForKeys keys (B.reconstruct rs (B.header τ.val)) then
    some ⟨B.reconstruct rs (B.header τ.val), h⟩ else none) = some τ
  rw [hr, dite_eq_left τ.property]

theorem goodForKeysCipher_honest_never_voided [DecidableEq (Header k w × Bytes)]
    (keys : Nat → Vec k)
    {cts : List (Nat × (Header k w × Bytes))}
    {part : KeyPart { τ : Tape w d // B.GoodForKeys keys τ } (Release k)}
    (h : checkKeyPart (B.goodForKeysCipher keys) cts part = true)
    {o : Nat × (Header k w × Bytes)} {e : Entry { τ : Tape w d // B.GoodForKeys keys τ }}
    (hp : (o, e) ∈ cts.zip part.entries)
    {τ : { τ : Tape w d // B.GoodForKeys keys τ }} {m : Bytes}
    (ho : o.2 = (B.goodForKeysCipher keys).encrypt τ m) : e.isVoid = false :=
  honest_never_voided (B.goodForKeysCipher_recovers keys) (B.goodForKeysCipher_reads keys) h hp ho

/-- On `B.cipher` itself: where the releases of a checked key part are the vectors `keys r.1` of one roster (`hpart`; the check
does not enforce this, it tests `authentic` only), an order sealed with a tape that is `B.GoodForKeys keys τ` is not marked void.
`WrapTail.slot_honest_block_goodForKeys_failure_le` counts the rosters at which `GoodForKeys` fails for a fixed tape: over `n`
honest `Setup::register` draws, for coins in `BoxMullerRange` (a hypothesis there, not derived for `cipher.rs::normals`) that do
not vary with the roster, at `n` up to the certificate's `nMax`, at most `2⁻³⁷⁷ … 2⁻⁴⁰⁶` (rank 5 `RomCompact`) and
`2⁻²¹⁷ … 2⁻²²²` (rank 5 direct, `Rom48`); rank 4: `2⁻¹²⁶ … 2⁻¹²⁸` and `2⁻⁷¹ … 2⁻⁷³`. -/
theorem honest_goodForKeys_never_voided [DecidableEq (Header k w × Bytes)]
    {keys : Nat → Vec k}
    {cts : List (Nat × (Header k w × Bytes))} {part : KeyPart (Tape w d) (Release k)}
    (h : checkKeyPart B.cipher cts part = true)
    (hpart : ∀ rs, part.keys = some rs → ∀ r ∈ rs, r.2 = keys r.1)
    {o : Nat × (Header k w × Bytes)} {e : Entry (Tape w d)}
    (hp : (o, e) ∈ cts.zip part.entries)
    {τ : Tape w d} (good : B.GoodForKeys keys τ) {m : Bytes}
    (ho : o.2 = B.cipher.encrypt τ m) : e.isVoid = false := by
  have A := accepts_of_check h
  cases e with
  | opened _ _ => rfl
  | void tk =>
    obtain ⟨rs, hrs, hnone⟩ := A.void o tk hp
    obtain ⟨_, hlen, hval⟩ := A.keys_some rs hrs
    rw [ho, B.openK_of_goodForKeys hlen hval (hpart rs hrs) good m] at hnone
    cases hnone

/-- Under the hypotheses of `honest_goodForKeys_never_voided`, a good honest order is charged nothing and gets its reservation
back. The other two conjuncts are `void_settle_honest_free_and_spoilers_cover_exact_cost` for the part's entries and hold for any
entries: no charge exceeds `cost`, charge and refund make `reserved`, and where an entry is void the charges come to `cost`. An
honest order on a draw that is not good can be marked void (`Example.tooth_large_flood_allows_void_on_unrestricted_cipher`) and
then pays its part. -/
theorem honest_goodForKeys_pays_zero [DecidableEq (Header k w × Bytes)]
    {keys : Nat → Vec k}
    {cts : List (Nat × (Header k w × Bytes))} {part : KeyPart (Tape w d) (Release k)}
    {reserved cost : Nat} (hc : cost ≤ reserved)
    (h : checkKeyPart B.cipher cts part = true)
    (hpart : ∀ rs, part.keys = some rs → ∀ r ∈ rs, r.2 = keys r.1) :
    (∀ o e, (o, e) ∈ cts.zip part.entries →
      ∀ τ m, B.GoodForKeys keys τ → o.2 = B.cipher.encrypt τ m →
        e.isVoid = false ∧
        ∀ s, (e, s) ∈ part.entries.zip (settle part.entries reserved cost) →
          s.charged = 0 ∧ s.refunded = reserved) ∧
    (∀ s ∈ settle part.entries reserved cost, s.charged ≤ cost ∧ s.charged + s.refunded = reserved) ∧
    (0 < voids part.entries → ((settle part.entries reserved cost).map Settled.charged).sum = cost) := by
  obtain ⟨hfree, hbd, hsum⟩ := void_settle_honest_free_and_spoilers_cover_exact_cost part.entries hc
  refine ⟨fun o e hp τ m good ho => ?_, hbd, hsum⟩
  have hnv : e.isVoid = false := B.honest_goodForKeys_never_voided h hpart hp good ho
  exact ⟨hnv, fun s hs => hfree (e, s) hs hnv⟩

end GoodDraw

#assert_std_axioms reads reconstruct_header recovers_of_margin recovers opens
  goodCipher_reads goodCipher_recovers goodCipher_opens goodCipher_honest_never_voided
  openK_of_good honest_good_never_voided openK_of_goodForKeys
  goodForKeysCipher_reads goodForKeysCipher_recovers goodForKeysCipher_honest_never_voided
  honest_goodForKeys_never_voided honest_goodForKeys_pays_zero
end Block

namespace Example
def setup : Setup 5 1 :=
  ⟨8387584, by decide, 13, fun _ _ _ => 0, fun _ _ _ => 0, .direct, fun _ _ _ => zero, fun _ _ _ => zero⟩

def sample (f : Int) : Coins 5 1 :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => f, fun _ _ _ => false, fun _ _ => 0⟩

theorem clean : authentic setup 0 (fun _ _ => 0) = true := by
  simp only [authentic, List.all_eq_true]
  intro j _ h _
  have e : dot (fun l => setup.matrix l j) (fun _ _ => 0) h = 0 := dot_zero _ h
  rw [e]
  change decide ((-4 : Int) ≤ 0 ∧ (0 : Int) ≤ 4 ∧ -4 ≤ center setup.q (0 - 0) ∧ center setup.q (0 - 0) ≤ 4) = true
  decide

theorem light_at (i : Nat) : ShortCoins setup (sample 1) i := by
  have m : mv setup.matrix (sample 1).r = fun _ _ => 0 := by
    funext j h; exact dot_zero _ h
  have e : expandedFirst setup (sample 1) = fun _ _ => 0 := by
    funext j h
    have hm : dot (setup.matrix j) (sample 1).r h = 0 := congrFun (congrFun m j) h
    simp only [expandedFirst, c1, first, hm]
    change expand 33550337 8192 ((compress 33550337 8192 (0+0) : Int).toNat) = 0
    decide
  intro h
  rw [m, e, show err setup.q (k := 5) (fun _ _ => 0) (fun _ _ => 0) = fun _ _ => 0 from rfl,
    zero_norm, show (sample 1).r = fun _ _ => 0 from rfl, zero_norm]
  exact (by decide : 4 * (0+0) + 1 ≤ (8387584 - 1) - (8387584 + 1) / 2)

theorem light : ShortCoins setup (sample 1) 0 := light_at 0

theorem direct_margin (a : Row 1) : margin setup (sample 1) 0 (fun _ _ => 0) a = true :=
  margin_of_short _ _ _ _ _ (by unfold Shipped; exact ⟨.inl rfl, .inl ⟨rfl,rfl⟩, by decide⟩) clean light

def block : Block 3 2 5 1 1 where
  positive := by decide
  enough := by decide
  fits := by decide
  rows := by decide
  setup := setup
  extra _ _ _ := zero
  coins _ := sample 1
  key _ := List.replicate 32 0
  aad _ := []

theorem block_goodTape (τ : Tape 1 1) : block.GoodTape τ := fun i z _ key =>
  margin_of_short setup (sample 1) i z _
    (by unfold Shipped; exact ⟨.inl rfl, .inl ⟨rfl, rfl⟩, by decide⟩) key (light_at i)

theorem block_goodForKeys (τ : Tape 1 1) : block.GoodForKeys (fun _ _ _ => 0) τ := fun i hi =>
  block_goodTape τ i (fun _ _ => 0) hi (by
    simp only [authentic, List.all_eq_true]
    intro j _ h _
    have e : dot (fun l => block.setup.matrix l j) (fun _ _ => 0) h = 0 := dot_zero _ h
    rw [e]
    change decide ((-4 : Int) ≤ 0 ∧ (0 : Int) ≤ 4 ∧ -4 ≤ center setup.q (0 - 0) ∧ center setup.q (0 - 0) ≤ 4) = true
    decide)

#tooth tooth_large_flood : ∀ a : Row 1, margin setup (sample 16775168) 0 (fun _ _ => 0) a ≠ true := by
  intro a h
  change bitMargin setup.M (sender setup (sample 16775168) 0)
    (project setup.q setup.scale (c1 setup (sample 16775168)) (fun _ _ => 0)) (fun j => bits (a j)) = true at h
  have t := List.all_eq_true.mp (List.all_eq_true.mp h 0 (List.mem_finRange _)) 0 (List.mem_finRange _)
  have y (v : Vec 5) : dot v (fun _ _ => 0) 0 = 0 := (commute v _ 0).trans (dot_zero _ 0)
  have x : dot (setup.publicKey 0) (sample 16775168).r 0 = 0 := dot_zero _ 0
  change close setup.M (center setup.q (expand setup.q 4 (compress setup.q 4
    (sender setup (sample 16775168) 0 0 + encode setup.M (bits (a 0) 0))) -
    project setup.q setup.scale (c1 setup (sample 16775168)) (fun _ _ => 0) 0 -
    encode setup.M (bits (a 0) 0))) = true at t
  rw [sender, x, project, y] at t
  cases hb : bits (a 0) 0 <;> rw [hb] at t <;> exact absurd t (by decide)

/-- A 2-of-3 `Block` whose coins have flood `16775168 = 2M` at every coordinate. This is outside what `cipher.rs::normals`
returns: 8.4 times `floodMax = 1991949` of the matching certificate. It shows that `Recovers B.cipher` is false for a `Block`
whose coins are not constrained, and that the void check then accepts a void for an order a tape made. It does not show a
failing draw inside `BoxMullerRange`. -/
def badBlock : Block 3 2 5 1 1 where
  positive := by decide
  enough := by decide
  fits := by decide
  rows := by decide
  setup := setup
  extra τ _ _ := τ 0 ⟨0, by decide⟩
  coins _ := sample 16775168
  key _ := List.replicate 32 0
  aad _ := []

#tooth tooth_large_flood_allows_void_on_unrestricted_cipher :
    let τ0 : Tape 1 1 := fun _ _ => zero
    let z0 : Vec 5 := fun _ _ => 0
    let rs0 : List (Release 5) := [(0, z0), (1, z0)]
    let ct := badBlock.cipher.encrypt τ0 []
    ¬ badBlock.GoodForKeys (fun _ => z0) τ0 ∧
    ¬ badBlock.GoodTape τ0 ∧
    (open Classical in badBlock.cipher.openK rs0 ct = none) ∧
    (open Classical in checkKeyPart badBlock.cipher [(0, ct)] ⟨[.void 0], some rs0⟩ = true) := by
  classical
  intro τ0 z0 rs0 ct
  have hclean_all : ∀ i, authentic setup i z0 = true := fun i => by
    simp only [authentic, List.all_eq_true]
    intro j _ h _
    have e : dot (fun l => setup.matrix l j) z0 h = 0 := dot_zero _ h
    rw [e]
    change decide ((-4 : Int) ≤ 0 ∧ (0 : Int) ≤ 4 ∧ -4 ≤ center setup.q (0 - 0) ∧ center setup.q (0 - 0) ≤ 4) = true
    decide
  have hngk : ¬ badBlock.GoodForKeys (fun _ => z0) τ0 := fun h =>
    tooth_large_flood (badBlock.shares τ0 0) (h 0 (by decide))
  have hngt : ¬ badBlock.GoodTape τ0 := fun h =>
    tooth_large_flood (badBlock.shares τ0 0) (h 0 z0 (by decide) (hclean_all 0))
  have hshare_const : ∀ (x : F) (i : Nat), badBlock.shares (fun _ _ => x) i 0 = x := by
    intro x i
    unfold Block.shares Packed.share Packed.tapePoly
    let constP : UniPoly F := ⟨[x]⟩
    have hconst : ∀ y : F, constP.eval y = x := fun y => by
      simp [constP, UniPoly.eval, UniPoly.evalCoeffs, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]
    rw [Dsig.Piop.Twist.lagrangePoly_eval,
      ← Dsig.Piop.Twist.eval_eq_interpAt badBlock.points.point _ 2 badBlock.points.positive
        badBlock.points.points constP (by simp [constP]) (fun j hj => by
          rw [hconst, dite_eq_left hj]
          unfold Block.expandTape badBlock
          dsimp only
          split <;> rfl)]
    exact hconst _
  have hread_seat : ∀ i, i < 3 → badBlock.readSeat (badBlock.header τ0) (i, z0) 0 = packWord (fun _ => true) := by
    intro i hi
    have hget : (badBlock.header τ0).2.getD i (.direct fun _ _ => 0) =
        wrap setup (sample 16775168) i (badBlock.shares τ0 i) := by
      simp only [Block.header, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
        Option.map_some, Option.getD_some, badBlock]
    unfold Block.readSeat
    rw [hget]
    change packWord (takeBits setup.M (project setup.q setup.scale (c1 setup (sample 16775168)) z0)
      (sendBits setup.M (sender setup (sample 16775168) i) fun j => bits (badBlock.shares τ0 i j)) 0) =
      packWord (fun _ => true)
    congr 1; funext h
    let idx : Index := ⟨16 * (0 : Fin 1).val + h.val, by omega⟩
    have hx : sender setup (sample 16775168) i idx.val = 16775168 := by
      unfold sender
      have hdot : dot (setup.publicKey i) (sample 16775168).r idx.val = 0 :=
        dot_zero (sample 16775168).r idx
      rw [hdot]
      rfl
    have hy : project setup.q setup.scale (c1 setup (sample 16775168)) z0 idx.val = 0 := by
      unfold project z0
      exact (commute _ _ idx).trans (dot_zero _ idx)
    have hbit : bits (badBlock.shares τ0 i 0) h = false := by
      have hs0 : badBlock.shares τ0 i 0 = zero := hshare_const zero i
      rw [hs0]
      have hz : ∀ k : Fin 16, bits (zero : F) k = false := by decide +kernel
      exact hz h
    change decide (compress1 (4 * setup.M + 1)
      (expand (4 * setup.M + 1) 4 (compress (4 * setup.M + 1) 4
        (sender setup (sample 16775168) i idx.val + encode setup.M (bits (badBlock.shares τ0 i 0) h))) -
        project setup.q setup.scale (c1 setup (sample 16775168)) z0 idx.val) = 1) = true
    rw [hx, hy, hbit]
    exact (by decide +kernel :
      decide (compress1 (4 * setup.M + 1)
        (expand (4 * setup.M + 1) 4 (compress (4 * setup.M + 1) 4
          (16775168 + encode setup.M false)) - 0) = 1) = true)
  have hrec_eq : badBlock.reconstruct rs0 (badBlock.header τ0) = fun _ _ => packWord (fun _ => true) := by
    funext j r
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    have hrec_const := Packed.recover_eq badBlock.points
      (badBlock.expandTape (fun _ _ => packWord (fun _ => true)) 0) [0, 1]
      (fun i => badBlock.readSeat (badBlock.header τ0) (rs0.getD i (0, fun _ _ => 0)) 0)
      (by decide) (by decide) (by decide) fun i hi => by
        have hc : i = 0 ∨ i = 1 := by omega
        rcases hc with rfl | rfl
        · exact (hread_seat 0 (by decide)).trans (hshare_const (packWord (fun _ => true)) 0).symm
        · exact (hread_seat 1 (by decide)).trans (hshare_const (packWord (fun _ => true)) 1).symm
    change Packed.recover badBlock.points [0, 1]
      (fun i => badBlock.readSeat (badBlock.header τ0) (rs0.getD i (0, fun _ _ => 0)) 0)
      (Fin.castLE badBlock.rows r) = packWord (fun _ => true)
    rw [hrec_const]
    have hr : r = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hr
    rfl
  have hct1 : ct.1 = badBlock.header τ0 := rfl
  have hopen_none : badBlock.cipher.openK rs0 ct = none := by
    unfold Cipher.openK Cipher.reopen
    have htape : badBlock.cipher.tapeOf rs0 ct = some (fun _ _ => packWord (fun _ => true)) := by
      change some (badBlock.reconstruct rs0 ct.1) = _
      rw [hct1, hrec_eq]
    rw [htape, Option.bind_some]
    cases hread : badBlock.cipher.read (fun _ _ => packWord (fun _ => true)) ct with
    | none => rfl
    | some m' =>
      simp only [Option.bind_some]
      have hne : badBlock.cipher.encrypt (fun _ _ => packWord (fun _ => true)) m' ≠ ct := by
        intro heq
        have hhd1 : (badBlock.cipher.encrypt (fun _ _ => packWord (fun _ => true)) m').1 = ct.1 :=
          congrArg Prod.fst heq
        rw [hct1] at hhd1
        have hhd := congrArg (fun h : Header 5 1 => h.2.getD 0 (.direct fun _ _ => 0)) hhd1
        have h1 : (badBlock.header (fun _ _ => packWord (fun _ => true))).2.getD 0 (.direct fun _ _ => 0) =
            wrap setup (sample 16775168) 0 (badBlock.shares (fun _ _ => packWord (fun _ => true)) 0) := by
          simp only [Block.header, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range (by decide : 0 < 3), Option.map_some, Option.getD_some, badBlock]
        have h2 : (badBlock.header τ0).2.getD 0 (.direct fun _ _ => 0) =
            wrap setup (sample 16775168) 0 (badBlock.shares τ0 0) := by
          simp only [Block.header, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range (by decide : 0 < 3), Option.map_some, Option.getD_some, badBlock]
        change (badBlock.header (fun _ _ => packWord (fun _ => true))).2.getD 0 (.direct fun _ _ => 0) =
          (badBlock.header τ0).2.getD 0 (.direct fun _ _ => 0) at hhd
        rw [h1, h2] at hhd
        have hw : ∀ a : Row 1, wrap setup (sample 16775168) 0 a =
            Wrap.direct (sendBits setup.M (sender setup (sample 16775168) 0) fun j => bits (a j)) :=
          fun _ => rfl
        rw [hw, hw] at hhd
        have h00 := congrFun (congrFun (Wrap.direct.inj hhd) 0) 0
        have hb1 : bits (badBlock.shares (fun _ _ => packWord (fun _ => true)) 0 0) 0 = true := by
          rw [hshare_const]; decide +kernel
        have hb0 : bits (badBlock.shares τ0 0 0) 0 = false := by
          rw [hshare_const]; decide +kernel
        have hx0 : sender setup (sample 16775168) 0 (16 * (0 : Fin 1).val + (0 : Fin 16).val) = 16775168 := by
          unfold sender
          have hdot : dot (setup.publicKey 0) (sample 16775168).r (16 * (0 : Fin 1).val + (0 : Fin 16).val) = 0 :=
            dot_zero (sample 16775168).r ⟨16 * (0 : Fin 1).val + (0 : Fin 16).val, by decide⟩
          rw [hdot]
          rfl
        change compress (4 * setup.M + 1) 4
            (sender setup (sample 16775168) 0 (16 * (0 : Fin 1).val + (0 : Fin 16).val) +
              encode setup.M (bits (badBlock.shares (fun _ _ => packWord (fun _ => true)) 0 0) 0)) =
          compress (4 * setup.M + 1) 4
            (sender setup (sample 16775168) 0 (16 * (0 : Fin 1).val + (0 : Fin 16).val) +
              encode setup.M (bits (badBlock.shares τ0 0 0) 0)) at h00
        rw [hx0, hb1, hb0] at h00
        exact absurd h00 (by decide +kernel)
      rw [ite_eq_right hne]; rfl
  have hvalid : badBlock.cipher.valid rs0 = true := by
    apply decide_eq_true
    refine ⟨by decide, fun r hr => ?_⟩
    simp only [rs0, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨by decide, hclean_all 0⟩
    · exact ⟨by decide, hclean_all 1⟩
  refine ⟨hngk, hngt, hopen_none, ?_⟩
  have hl : rs0.length = badBlock.cipher.t := rfl
  unfold checkKeyPart keysOk entryOk
  simp [Entry.isVoid, hvalid, hopen_none, hl]

#assert_std_axioms clean light_at light direct_margin block_goodTape block_goodForKeys tooth_large_flood
  tooth_large_flood_allows_void_on_unrestricted_cipher
end Example

/-! ## Finite-distribution Chernoff tail engine (reused by `SlotWraps` and `BlindKem`) -/

namespace Tail

section Sums
variable {α β : Type}

def sumOver (l : List α) (f : α → Nat) : Nat := (l.map f).sum

@[simp] theorem sumOver_nil (f : α → Nat) : sumOver [] f = 0 := rfl

@[simp] theorem sumOver_cons (x : α) (l : List α) (f : α → Nat) :
    sumOver (x :: l) f = f x + sumOver l f := by
  simp [sumOver]

theorem sumOver_append (l l' : List α) (f : α → Nat) :
    sumOver (l ++ l') f = sumOver l f + sumOver l' f := by
  simp [sumOver]

theorem sumOver_map (g : β → α) (l : List β) (f : α → Nat) :
    sumOver (l.map g) f = sumOver l (fun x => f (g x)) := by
  simp [sumOver, Function.comp_def]

theorem sumOver_flatMap (g : β → List α) (l : List β) (f : α → Nat) :
    sumOver (l.flatMap g) f = sumOver l (fun x => sumOver (g x) f) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, sumOver_append, ih]

theorem sumOver_reverse (l : List α) (f : α → Nat) :
    sumOver l.reverse f = sumOver l f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.reverse_cons, sumOver_append, sumOver_cons, sumOver_nil, Nat.add_zero, ih]
    omega

theorem sumOver_le {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    sumOver l f ≤ sumOver l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    simp only [sumOver_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem sumOver_congr {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x = g x) :
    sumOver l f = sumOver l g :=
  Nat.le_antisymm (sumOver_le fun x hx => Nat.le_of_eq (h x hx))
    (sumOver_le fun x hx => Nat.le_of_eq (h x hx).symm)

theorem sumOver_mul_left (c : Nat) (l : List α) (f : α → Nat) :
    sumOver l (fun x => c * f x) = c * sumOver l f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih, Nat.mul_add]

theorem sumOver_mul_right (c : Nat) (l : List α) (f : α → Nat) :
    sumOver l (fun x => f x * c) = sumOver l f * c := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Nat.add_mul]

theorem sumOver_const (c : Nat) (l : List α) : sumOver l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem sumOver_add (l : List α) (f g : α → Nat) :
    sumOver l (fun x => f x + g x) = sumOver l f + sumOver l g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [sumOver_cons, ih]; omega

theorem countP_eq_sumOver (p : α → Bool) (l : List α) :
    l.countP p = sumOver l (fun x => if p x then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.countP_cons, sumOver_cons, ih]
    cases p x <;> simp <;> omega

theorem countP_mul_le_sumOver {l : List α} {p : α → Bool} {f : α → Nat} {c : Nat}
    (h : ∀ x ∈ l, p x = true → c ≤ f x) : l.countP p * c ≤ sumOver l f := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hrest := ih fun y hy => h y (by simp [hy])
    by_cases hp : p x = true
    · have hx := h x (by simp) hp
      simp only [List.countP_cons_of_pos hp, sumOver_cons, Nat.add_mul, Nat.one_mul]; omega
    · simp only [List.countP_cons_of_neg hp, sumOver_cons]; omega

theorem countP_mono {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = true → q x = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have hr := ih fun y hy => h y (by simp [hy])
    by_cases hp : p x = true
    · have hq := h x (by simp) hp
      simp only [List.countP_cons_of_pos hp, List.countP_cons_of_pos hq]; omega
    · simp only [List.countP_cons_of_neg hp, List.countP_cons]; split <;> omega

theorem countP_or_le (l : List α) (p q : α → Bool) :
    l.countP (fun x => p x || q x) ≤ l.countP p + l.countP q := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    simp only [List.countP_cons]
    cases p x <;> cases q x <;> simp <;> omega

theorem countP_any_le (l : List α) : ∀ (bs : List (α → Bool)),
    l.countP (fun x => bs.any (· x)) ≤ sumOver bs (fun b => l.countP b)
  | [] => by simp
  | b :: bs => by
    have ih := countP_any_le l bs
    have hor := countP_or_le l b (fun x => bs.any (· x))
    have eq : l.countP (fun x => (b :: bs).any (· x)) =
        l.countP (fun x => b x || bs.any (· x)) := rfl
    rw [eq, sumOver_cons]
    omega

theorem countP_any_uniform_le {l : List α} {bs : List (α → Bool)} {N D : Nat}
    (h : ∀ b ∈ bs, l.countP b * D ≤ N * l.length) :
    l.countP (fun x => bs.any (· x)) * D ≤ bs.length * N * l.length := by
  have h1 : l.countP (fun x => bs.any (· x)) * D ≤ sumOver bs (fun b => l.countP b) * D :=
    Nat.mul_le_mul_right D (countP_any_le l bs)
  rw [← sumOver_mul_right] at h1
  have h2 : sumOver bs (fun b => l.countP b * D) ≤ sumOver bs (fun _ => N * l.length) :=
    sumOver_le h
  rw [sumOver_const] at h2
  calc l.countP (fun x => bs.any (· x)) * D ≤ bs.length * (N * l.length) := Nat.le_trans h1 h2
    _ = bs.length * N * l.length := by rw [Nat.mul_assoc]

theorem sumOver_inj_le [DecidableEq β] (φ : α → β) (F : β → Nat) :
    ∀ (A : List α) (B : List β), A.Nodup →
      (∀ a ∈ A, φ a ∈ B) →
      (∀ a₁ ∈ A, ∀ a₂ ∈ A, φ a₁ = φ a₂ → a₁ = a₂) →
      sumOver A (fun a => F (φ a)) ≤ sumOver B F
  | [], _, _, _, _ => Nat.zero_le _
  | a :: as, B, hnd, hmem, hinj => by
    rw [List.nodup_cons] at hnd
    have haB : φ a ∈ B := hmem a (by simp)
    have hsplit : sumOver B F = F (φ a) + sumOver (B.erase (φ a)) F := by
      clear hnd hmem hinj as
      induction B with
      | nil => cases haB
      | cons b bs ih =>
        simp only [List.erase_cons, sumOver_cons]
        by_cases hba : b == φ a
        · have heq : b = φ a := eq_of_beq hba
          subst heq; simp
        · simp only [hba, Bool.false_eq_true, ↓reduceIte, sumOver_cons]
          have hmem' : φ a ∈ bs := by
            rcases List.mem_cons.mp haB with rfl | h
            · simp at hba
            · exact h
          have := ih hmem'
          omega
    rw [sumOver_cons, hsplit]
    refine Nat.add_le_add_left (sumOver_inj_le φ F as (B.erase (φ a)) hnd.2 ?_ ?_) _
    · intro x hx
      have hne : φ x ≠ φ a := fun heq =>
        hnd.1 (hinj x (by simp [hx]) a (by simp) heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hmem x (by simp [hx]))
    · intro x hx y hy heq
      exact hinj x (by simp [hx]) y (by simp [hy]) heq

def pairSpace (U : List α) (V : List β) : List (α × β) :=
  U.flatMap fun x => V.map (x, ·)

theorem length_pairSpace (U : List α) (V : List β) :
    (pairSpace U V).length = U.length * V.length := by
  induction U with
  | nil => simp [pairSpace]
  | cons x U ih =>
    simp only [pairSpace, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [← pairSpace, ih]; omega

theorem mem_pairSpace {U : List α} {V : List β} {p : α × β} :
    p ∈ pairSpace U V ↔ p.1 ∈ U ∧ p.2 ∈ V := by
  simp only [pairSpace, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩; exact ⟨p.1, hx, p.2, hy, rfl⟩

theorem sumOver_pairSpace (U : List α) (V : List β) (f : α → Nat) (g : β → Nat) :
    sumOver (pairSpace U V) (fun p => f p.1 * g p.2) = sumOver U f * sumOver V g := by
  simp only [pairSpace, sumOver_flatMap, sumOver_map, sumOver_mul_left, sumOver_mul_right]

theorem countP_pairSpace_left (U : List α) (V : List β) (p : α → Bool) :
    (pairSpace U V).countP (fun x => p x.1) = U.countP p * V.length := by
  rw [countP_eq_sumOver, countP_eq_sumOver]
  have h1 := sumOver_pairSpace U V (fun x => if p x then 1 else 0) (fun _ => 1)
  have h2 : sumOver (pairSpace U V) (fun x => if p x.1 then 1 else 0) =
      sumOver (pairSpace U V) (fun x => (if p x.1 then 1 else 0) * 1) :=
    sumOver_congr fun _ _ => (Nat.mul_one _).symm
  rw [h2, h1, sumOver_const, Nat.mul_one]

theorem countP_pairSpace_right (U : List α) (V : List β) (p : β → Bool) :
    (pairSpace U V).countP (fun x => p x.2) = U.length * V.countP p := by
  rw [countP_eq_sumOver, countP_eq_sumOver]
  have h1 := sumOver_pairSpace U V (fun _ => 1) (fun y => if p y then 1 else 0)
  have h2 : sumOver (pairSpace U V) (fun x => if p x.2 then 1 else 0) =
      sumOver (pairSpace U V) (fun x => 1 * (if p x.2 then 1 else 0)) :=
    sumOver_congr fun _ _ => (Nat.one_mul _).symm
  rw [h2, h1, sumOver_const, Nat.mul_one]

def seqs (U : List α) : Nat → List (List α)
  | 0 => [[]]
  | m + 1 => U.flatMap fun x => (seqs U m).map (x :: ·)

theorem length_seqs (U : List α) (m : Nat) : (seqs U m).length = U.length ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [seqs, List.length_flatMap, List.length_map, ih, Nat.pow_succ]
    have hconst : (U.map fun _ => U.length ^ m).sum = U.length * U.length ^ m := by
      have := sumOver_const (U.length ^ m) U
      simpa [sumOver] using this
    rw [hconst, Nat.mul_comm]

theorem sumOver_seqs_succ (U : List α) (m : Nat) (F : List α → Nat) :
    sumOver (seqs U (m + 1)) F = sumOver U fun x => sumOver (seqs U m) fun xs => F (x :: xs) := by
  simp only [seqs, sumOver_flatMap, sumOver_map]

theorem mem_seqs {U : List α} : ∀ {m : Nat} {xs : List α},
    xs ∈ seqs U m → xs.length = m ∧ ∀ x ∈ xs, x ∈ U
  | 0, xs, h => by
    simp [seqs] at h; subst h; simp
  | m + 1, xs, h => by
    simp only [seqs, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, hx, ys, hys, rfl⟩ := h
    obtain ⟨hl, hm⟩ := mem_seqs hys
    refine ⟨by simp [hl], fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hx
    · exact hm z hz'

theorem sumOver_seqs_coord (U : List α) (f : α → Nat) (d : α) :
    ∀ (m i : Nat), i < m →
      sumOver (seqs U m) (fun xs => f (xs.getD i d)) * U.length =
        sumOver U f * (seqs U m).length
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, 0, _ => by
    rw [sumOver_seqs_succ, length_seqs]
    have hstep : ∀ x ∈ U, sumOver (seqs U m) (fun xs => f ((x :: xs).getD 0 d)) =
        (seqs U m).length * f x := fun x _ => by
      simpa [List.getD_cons_zero] using sumOver_const (f x) (seqs U m)
    rw [sumOver_congr hstep, sumOver_mul_left, length_seqs, Nat.pow_succ]
    ac_rfl
  | m + 1, i + 1, hi => by
    rw [sumOver_seqs_succ, length_seqs]
    have ih := sumOver_seqs_coord U f d m i (Nat.lt_of_succ_lt_succ hi)
    have hstep : ∀ x ∈ U, sumOver (seqs U m) (fun xs => f ((x :: xs).getD (i + 1) d)) =
        sumOver (seqs U m) (fun xs => f (xs.getD i d)) := fun x _ => by
      simp
    rw [sumOver_congr hstep, sumOver_const, Nat.mul_assoc, ih, length_seqs, Nat.pow_succ]
    ac_rfl

theorem countP_seqs_coord (U : List α) (p : α → Bool) (d : α) {m i : Nat} (hi : i < m) :
    (seqs U m).countP (fun xs => p (xs.getD i d)) * U.length =
      U.countP p * (seqs U m).length := by
  rw [countP_eq_sumOver, countP_eq_sumOver]
  exact sumOver_seqs_coord U (fun x => if p x then 1 else 0) d m i hi

theorem prod_ofFn_inv {m : Nat} (f : Fin m → Nat) (inv : Fin m → Fin m)
    (hinv : ∀ i, inv (inv i) = i) :
    (List.ofFn fun i => f (inv i)).prod = (List.ofFn f).prod := by
  have hperm : ∀ (l l' : List (Fin m)),
      l.Nodup → l'.Nodup → (∀ x, x ∈ l ↔ x ∈ l') → (l.map f).prod = (l'.map f).prod := by
    intro l
    induction l with
    | nil =>
      intro l' _ _ hiff
      cases l' with
      | nil => rfl
      | cons y _ => exact absurd ((hiff y).mpr (by simp)) (by simp)
    | cons x xs ih =>
      intro l' hndl hndl' hiff
      rw [List.nodup_cons] at hndl
      have hxm : x ∈ l' := (hiff x).mp (by simp)
      have hsplit : (l'.map f).prod = f x * ((l'.erase x).map f).prod := by
        clear hndl hiff xs ih
        induction l' with
        | nil => cases hxm
        | cons y ys ih =>
          simp only [List.erase_cons, List.map_cons, List.prod_cons]
          by_cases hxy : y == x
          · have heq : y = x := eq_of_beq hxy; subst heq; simp
          · simp only [hxy, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons]
            have hxm' : x ∈ ys := by
              rcases List.mem_cons.mp hxm with rfl | h
              · simp at hxy
              · exact h
            rw [ih (List.nodup_cons.mp hndl').2 hxm']; ac_rfl
      rw [List.map_cons, List.prod_cons, hsplit]
      congr 1
      refine ih (l'.erase x) hndl.2 (hndl'.erase x) fun z => ?_
      constructor
      · intro hz
        have hne : z ≠ x := fun heq => hndl.1 (heq ▸ hz)
        exact (List.mem_erase_of_ne hne).mpr ((hiff z).mp (by simp [hz]))
      · intro hz
        have hnot : x ∉ l'.erase x := List.Nodup.not_mem_erase hndl'
        have hne : z ≠ x := fun heq => hnot (heq ▸ hz)
        have hzm : z ∈ l' := List.mem_of_mem_erase hz
        rcases List.mem_cons.mp ((hiff z).mpr hzm) with rfl | h
        · exact absurd rfl hne
        · exact h
  have h1 : (List.ofFn fun i => f (inv i)) = ((List.finRange m).map inv).map f := by
    rw [List.map_map]; apply List.ext_getElem <;> simp
  have h2 : List.ofFn f = (List.finRange m).map f := by
    apply List.ext_getElem <;> simp
  rw [h1, h2]
  refine hperm _ _ ?_ (List.nodup_finRange m) ?_
  · exact List.pairwise_map.mpr ((List.nodup_finRange m).imp fun h hab =>
      h (by have := congrArg inv hab; rwa [hinv _, hinv _] at this))
  · intro x
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨inv x, hinv x⟩

end Sums

/-! ### Exact integer exponential weights, symmetry, and MGF bounds -/

def expW (P Q B : Nat) (v : Int) : Nat :=
  P ^ (v + B).toNat * Q ^ (B - v).toNat

theorem expW_zero (P Q B : Nat) : expW P Q B 0 = P ^ B * Q ^ B := by
  unfold expW
  have e1 : ((0 : Int) + ↑B).toNat = B := by omega
  have e2 : (↑B - (0 : Int)).toNat = B := by omega
  rw [e1, e2]

theorem expW_add {P Q B₁ B₂ : Nat} {v₁ v₂ : Int}
    (h₁ : v₁.natAbs ≤ B₁) (h₂ : v₂.natAbs ≤ B₂) :
    expW P Q (B₁ + B₂) (v₁ + v₂) = expW P Q B₁ v₁ * expW P Q B₂ v₂ := by
  unfold expW
  have e1 : (v₁ + v₂ + ↑(B₁ + B₂)).toNat = (v₁ + ↑B₁).toNat + (v₂ + ↑B₂).toNat := by omega
  have e2 : (↑(B₁ + B₂) - (v₁ + v₂)).toNat = (↑B₁ - v₁).toNat + (↑B₂ - v₂).toNat := by omega
  rw [e1, e2, Nat.pow_add, Nat.pow_add]
  ac_rfl

theorem expW_mono {P Q B : Nat} (hQP : Q ≤ P) {u v : Int}
    (hlo : -(B : Int) ≤ u) (huv : u ≤ v) (hhi : v ≤ B) :
    expW P Q B u ≤ expW P Q B v := by
  unfold expW
  obtain ⟨d, hd⟩ : ∃ d : Nat, v = u + d := ⟨(v - u).toNat, by omega⟩
  subst hd
  have e1 : (u + ↑d + ↑B).toNat = (u + ↑B).toNat + d := by omega
  have e2 : (↑B - u).toNat = (↑B - (u + ↑d)).toNat + d := by omega
  rw [e1, e2, Nat.pow_add, Nat.pow_add]
  calc P ^ (u + ↑B).toNat * (Q ^ (↑B - (u + ↑d)).toNat * Q ^ d)
      = P ^ (u + ↑B).toNat * Q ^ (↑B - (u + ↑d)).toNat * Q ^ d := by ac_rfl
    _ ≤ P ^ (u + ↑B).toNat * Q ^ (↑B - (u + ↑d)).toNat * P ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQP d)
    _ = P ^ (u + ↑B).toNat * P ^ d * Q ^ (↑B - (u + ↑d)).toNat := by ac_rfl

theorem expW_abs_le {P Q B τ : Nat} (hQP : Q ≤ P) {v : Int}
    (hτ : τ ≤ v.natAbs) (hB : v.natAbs ≤ B) :
    expW P Q B (τ : Int) ≤ expW P Q B v + expW P Q B (-v) := by
  by_cases hv : 0 ≤ v
  · have hle : (τ : Int) ≤ v := by omega
    exact Nat.le_trans (expW_mono hQP (by omega) hle (by omega)) (Nat.le_add_right _ _)
  · have hle : (τ : Int) ≤ -v := by omega
    exact Nat.le_trans (expW_mono hQP (by omega) hle (by omega)) (Nat.le_add_left _ _)

theorem expW_cosh_step {P Q B x : Nat} (hQP : Q ≤ P) (hx : x + 1 ≤ B) :
    expW P Q B (x : Int) + expW P Q B (-(x : Int)) ≤
      expW P Q B ((x + 1 : Nat) : Int) + expW P Q B (-((x + 1 : Nat) : Int)) := by
  unfold expW
  have e1 : ((x : Int) + ↑B).toNat = B + x := by omega
  have e2 : (↑B - (x : Int)).toNat = B - x := by omega
  have e3 : (-(x : Int) + ↑B).toNat = B - x := by omega
  have e4 : (↑B - -(x : Int)).toNat = B + x := by omega
  have e5 : (((x + 1 : Nat) : Int) + ↑B).toNat = B + x + 1 := by omega
  have e6 : (↑B - ((x + 1 : Nat) : Int)).toNat = B - x - 1 := by omega
  have e7 : (-((x + 1 : Nat) : Int) + ↑B).toNat = B - x - 1 := by omega
  have e8 : (↑B - -((x + 1 : Nat) : Int)).toNat = B + x + 1 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  let r := B - x - 1
  have hbx : B - x = r + 1 := by omega
  have hpb : B + x = r + (2 * x + 1) := by omega
  rw [hbx, hpb]
  have h1 : P ^ (r + (2 * x + 1)) * Q ^ (r + 1) = P ^ r * Q ^ r * (P ^ (2 * x + 1) * Q) := by
    rw [Nat.pow_add, Nat.pow_succ Q r]; ac_rfl
  have h2 : P ^ (r + 1) * Q ^ (r + (2 * x + 1)) = P ^ r * Q ^ r * (Q ^ (2 * x + 1) * P) := by
    rw [Nat.pow_succ P r, Nat.pow_add]; ac_rfl
  have h3 : P ^ (r + (2 * x + 1) + 1) * Q ^ (r + 1 - 1) = P ^ r * Q ^ r * (P ^ (2 * x + 1) * P) := by
    rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.pow_add]; ac_rfl
  have h4 : P ^ (r + 1 - 1) * Q ^ (r + (2 * x + 1) + 1) = P ^ r * Q ^ r * (Q ^ (2 * x + 1) * Q) := by
    rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.pow_add]; ac_rfl
  rw [h1, h2, h3, h4, ← Nat.mul_add, ← Nat.mul_add]
  refine Nat.mul_le_mul_left _ ?_
  have hpow : Q ^ (2 * x + 1) ≤ P ^ (2 * x + 1) := Nat.pow_le_pow_left hQP _
  obtain ⟨dp, rfl⟩ : ∃ d, P = Q + d := ⟨P - Q, by omega⟩
  obtain ⟨dq, hdq⟩ : ∃ d, (Q + dp) ^ (2 * x + 1) = Q ^ (2 * x + 1) + d :=
    ⟨(Q + dp) ^ (2 * x + 1) - Q ^ (2 * x + 1), by omega⟩
  rw [hdq]
  simp only [Nat.add_mul, Nat.mul_add]
  omega

theorem expW_cosh_mono {P Q B x y : Nat} (hQP : Q ≤ P) (hxy : x ≤ y) (hy : y ≤ B) :
    expW P Q B (x : Int) + expW P Q B (-(x : Int)) ≤
      expW P Q B (y : Int) + expW P Q B (-(y : Int)) := by
  induction hxy with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    exact Nat.le_trans (ih (by omega)) (expW_cosh_step hQP hy)

theorem expW_cosh_abs_mono {P Q B : Nat} (hQP : Q ≤ P) {u v : Int}
    (huv : u.natAbs ≤ v.natAbs) (hv : v.natAbs ≤ B) :
    expW P Q B u + expW P Q B (-u) ≤ expW P Q B v + expW P Q B (-v) := by
  have hsym (z : Int) : expW P Q B z + expW P Q B (-z) =
      expW P Q B (z.natAbs : Int) + expW P Q B (-(z.natAbs : Int)) := by
    by_cases hz : 0 ≤ z
    · have : (z.natAbs : Int) = z := by omega
      rw [this]
    · have : (z.natAbs : Int) = -z := by omega
      rw [this, Int.neg_neg, Nat.add_comm]
  rw [hsym u, hsym v]
  exact expW_cosh_mono hQP huv hv

/-- A finite integer distribution is symmetric when negating every sample preserves every sum. -/
def Symm (U : List Int) : Prop :=
  ∀ g : Int → Nat, sumOver U g = sumOver U (fun x => g (-x))

theorem symm_of_rev (U : List Int) (h : U.reverse = U.map (-·)) : Symm U := by
  intro g
  rw [← sumOver_reverse U g, h, sumOver_map]

theorem Symm.seqs_sum {U : List Int} (hU : Symm U) : ∀ m, Symm ((seqs U m).map List.sum)
  | 0 => fun g => by simp [seqs]
  | m + 1 => fun g => by
    have ih := Symm.seqs_sum hU m
    simp only [sumOver_map]
    rw [sumOver_seqs_succ, sumOver_seqs_succ]
    have h1 : ∀ x ∈ U, sumOver (seqs U m) (fun xs => g (x + xs.sum)) =
        sumOver (seqs U m) (fun xs => g (x + -xs.sum)) := fun x _ => by
      have := ih (fun y => g (x + y))
      simpa only [sumOver_map] using this
    have h2 : sumOver U (fun x => sumOver (seqs U m) (fun xs => g (x + -xs.sum))) =
        sumOver U (fun x => sumOver (seqs U m) (fun xs => g (-x + -xs.sum))) :=
      hU (fun x => sumOver (seqs U m) (fun xs => g (x + -xs.sum)))
    calc sumOver U (fun x => sumOver (seqs U m) (fun xs => g (x :: xs).sum))
        = sumOver U (fun x => sumOver (seqs U m) (fun xs => g (x + xs.sum))) := by
            simp only [List.sum_cons]
      _ = sumOver U (fun x => sumOver (seqs U m) (fun xs => g (x + -xs.sum))) := sumOver_congr h1
      _ = sumOver U (fun x => sumOver (seqs U m) (fun xs => g (-x + -xs.sum))) := h2
      _ = sumOver U (fun x => sumOver (seqs U m) (fun xs => g (-(x :: xs).sum))) := by
            apply sumOver_congr; intro x _; apply sumOver_congr; intro xs _
            simp only [List.sum_cons]; congr 1; omega

theorem Symm.scale_le {U : List Int} (hU : Symm U) {P Q B Bx c : Nat}
    (hQP : Q ≤ P) (hb : ∀ x ∈ U, x.natAbs ≤ Bx) {a : Int} (ha : a.natAbs ≤ c) (hcB : c * Bx ≤ B) :
    sumOver U (fun x => expW P Q B (a * x)) ≤ sumOver U (fun x => expW P Q B ((c : Int) * x)) := by
  have hsym (r : Int) : sumOver U (fun x => expW P Q B (r * x)) =
      sumOver U (fun x => expW P Q B (-(r * x))) := by
    have := hU (fun x => expW P Q B (r * x))
    simpa only [Int.mul_neg] using this
  have h2 : sumOver U (fun x => expW P Q B (a * x) + expW P Q B (-(a * x))) ≤
      sumOver U (fun x => expW P Q B ((c : Int) * x) + expW P Q B (-((c : Int) * x))) := by
    apply sumOver_le
    intro x hx
    have hmul : (a * x).natAbs ≤ ((c : Int) * x).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_right _ ha
    have hbd : ((c : Int) * x).natAbs ≤ B := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_trans (Nat.mul_le_mul_left c (hb x hx)) hcB
    exact expW_cosh_abs_mono hQP hmul hbd
  rw [sumOver_add, sumOver_add, ← hsym a, ← hsym (c : Int)] at h2
  omega

def MgfBound {α : Type} (P Q B : Nat) (U : List α) (f : α → Int) (num den : Nat) : Prop :=
  sumOver U (fun x => expW P Q B (f x)) * den ≤ num * (U.length * (P ^ B * Q ^ B))

theorem MgfBound.mono_num {α : Type} {P Q B n₁ n₂ d : Nat} {U : List α} {f : α → Int}
    (h : MgfBound P Q B U f n₁ d) (hle : n₁ ≤ n₂) : MgfBound P Q B U f n₂ d :=
  Nat.le_trans h (Nat.mul_le_mul_right _ hle)

theorem MgfBound.of_rat {α : Type} {P Q B n₁ d₁ n₂ d₂ : Nat} {U : List α} {f : α → Int}
    (hd₁ : 0 < d₁) (h : MgfBound P Q B U f n₁ d₁) (hrat : n₁ * d₂ ≤ n₂ * d₁) :
    MgfBound P Q B U f n₂ d₂ := by
  unfold MgfBound at h ⊢
  apply Nat.le_of_mul_le_mul_right _ hd₁
  calc sumOver U (fun x => expW P Q B (f x)) * d₂ * d₁
      = sumOver U (fun x => expW P Q B (f x)) * d₁ * d₂ := by ac_rfl
    _ ≤ n₁ * (U.length * (P ^ B * Q ^ B)) * d₂ := Nat.mul_le_mul_right d₂ h
    _ = (n₁ * d₂) * (U.length * (P ^ B * Q ^ B)) := by ac_rfl
    _ ≤ (n₂ * d₁) * (U.length * (P ^ B * Q ^ B)) := Nat.mul_le_mul_right _ hrat
    _ = n₂ * (U.length * (P ^ B * Q ^ B)) * d₁ := by ac_rfl

theorem MgfBound.add {α β : Type} {P Q B₁ B₂ n₁ d₁ n₂ d₂ : Nat}
    {U : List α} {V : List β} {f₁ : α → Int} {f₂ : β → Int}
    (hb₁ : ∀ x ∈ U, (f₁ x).natAbs ≤ B₁) (hb₂ : ∀ y ∈ V, (f₂ y).natAbs ≤ B₂)
    (h₁ : MgfBound P Q B₁ U f₁ n₁ d₁) (h₂ : MgfBound P Q B₂ V f₂ n₂ d₂) :
    MgfBound P Q (B₁ + B₂) (pairSpace U V) (fun p => f₁ p.1 + f₂ p.2) (n₁ * n₂) (d₁ * d₂) := by
  unfold MgfBound at h₁ h₂ ⊢
  have heq : sumOver (pairSpace U V) (fun p => expW P Q (B₁ + B₂) (f₁ p.1 + f₂ p.2)) =
      sumOver U (fun x => expW P Q B₁ (f₁ x)) * sumOver V (fun y => expW P Q B₂ (f₂ y)) := by
    rw [← sumOver_pairSpace]
    exact sumOver_congr fun p hp =>
      expW_add (hb₁ p.1 (mem_pairSpace.mp hp).1) (hb₂ p.2 (mem_pairSpace.mp hp).2)
  rw [heq, length_pairSpace, Nat.pow_add, Nat.pow_add]
  calc sumOver U (fun x => expW P Q B₁ (f₁ x)) * sumOver V (fun y => expW P Q B₂ (f₂ y)) * (d₁ * d₂)
      = (sumOver U (fun x => expW P Q B₁ (f₁ x)) * d₁) *
          (sumOver V (fun y => expW P Q B₂ (f₂ y)) * d₂) := by ac_rfl
    _ ≤ (n₁ * (U.length * (P ^ B₁ * Q ^ B₁))) * (n₂ * (V.length * (P ^ B₂ * Q ^ B₂))) :=
        Nat.mul_le_mul h₁ h₂
    _ = n₁ * n₂ * (U.length * V.length * (P ^ B₁ * P ^ B₂ * (Q ^ B₁ * Q ^ B₂))) := by ac_rfl

theorem MgfBound.tail_le {α : Type} {P Q B τ num den : Nat}
    (hQ : 0 < Q) (hQP : Q ≤ P) (hτB : τ ≤ B)
    {Ω : List α} {f : α → Int}
    (hb : ∀ ω ∈ Ω, (f ω).natAbs ≤ B)
    (hpos : MgfBound P Q B Ω f num den)
    (hneg : MgfBound P Q B Ω (fun ω => -f ω) num den) :
    Ω.countP (fun ω => decide (τ ≤ (f ω).natAbs)) * (P ^ τ * den) ≤
      2 * Q ^ τ * num * Ω.length := by
  have hm : Ω.countP (fun ω => decide (τ ≤ (f ω).natAbs)) * expW P Q B (τ : Int) ≤
      sumOver Ω (fun ω => expW P Q B (f ω)) + sumOver Ω (fun ω => expW P Q B (-f ω)) := by
    rw [← sumOver_add]
    exact countP_mul_le_sumOver fun ω hω hp =>
      expW_abs_le hQP (of_decide_eq_true hp) (hb ω hω)
  have he : expW P Q B (τ : Int) * Q ^ τ = P ^ τ * (P ^ B * Q ^ B) := by
    unfold expW
    have e1 : ((τ : Int) + ↑B).toNat = B + τ := by omega
    have e2 : (↑B - (τ : Int)).toNat = B - τ := by omega
    rw [e1, e2, Nat.pow_add]
    have e3 : Q ^ (B - τ) * Q ^ τ = Q ^ B := by rw [← Nat.pow_add, Nat.sub_add_cancel hτB]
    calc P ^ B * P ^ τ * Q ^ (B - τ) * Q ^ τ
        = P ^ τ * (P ^ B * (Q ^ (B - τ) * Q ^ τ)) := by ac_rfl
      _ = P ^ τ * (P ^ B * Q ^ B) := by rw [e3]
  have hPQ : 0 < P ^ B * Q ^ B :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hQ)
  apply Nat.le_of_mul_le_mul_right _ hPQ
  calc Ω.countP (fun ω => decide (τ ≤ (f ω).natAbs)) * (P ^ τ * den) * (P ^ B * Q ^ B)
      = Ω.countP (fun ω => decide (τ ≤ (f ω).natAbs)) * (P ^ τ * (P ^ B * Q ^ B)) * den := by ac_rfl
    _ = Ω.countP (fun ω => decide (τ ≤ (f ω).natAbs)) * expW P Q B (τ : Int) * (Q ^ τ * den) := by
        rw [← he]; ac_rfl
    _ ≤ (sumOver Ω (fun ω => expW P Q B (f ω)) + sumOver Ω (fun ω => expW P Q B (-f ω))) *
          (Q ^ τ * den) := Nat.mul_le_mul_right _ hm
    _ = Q ^ τ * (sumOver Ω (fun ω => expW P Q B (f ω)) * den +
          sumOver Ω (fun ω => expW P Q B (-f ω)) * den) := by
        rw [Nat.add_mul, Nat.mul_add]; congr 1 <;> ac_rfl
    _ ≤ Q ^ τ * (num * (Ω.length * (P ^ B * Q ^ B)) + num * (Ω.length * (P ^ B * Q ^ B))) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add hpos hneg)
    _ = 2 * Q ^ τ * num * Ω.length * (P ^ B * Q ^ B) := by
        rw [← Nat.two_mul]; ac_rfl

/-! ### Linear combinations over `seqs U m` -/

def linComb (m : Nat) (c : Fin m → Int) (xs : List Int) : Int :=
  (List.ofFn fun i : Fin m => c i * xs.getD i.val 0).sum

theorem linComb_succ (m : Nat) (c : Fin (m + 1) → Int) (x : Int) (xs : List Int) :
    linComb (m + 1) c (x :: xs) = c 0 * x + linComb m (fun i => c i.succ) xs := by
  unfold linComb; rw [List.ofFn_succ, List.sum_cons]; rfl

theorem linComb_neg (m : Nat) (c : Fin m → Int) (xs : List Int) :
    -linComb m c xs = linComb m (fun i => -c i) xs := by
  induction m generalizing xs with
  | zero => simp [linComb]
  | succ m ih =>
    unfold linComb at ih ⊢
    rw [List.ofFn_succ, List.ofFn_succ, List.sum_cons, List.sum_cons, Int.neg_add, Int.neg_mul]
    congr 1
    have htail : ∀ (k : Nat) (f : Fin k → Int), -(List.ofFn f).sum = (List.ofFn fun i => -f i).sum := by
      intro k f
      induction k with
      | zero => simp
      | succ k ihk => rw [List.ofFn_succ, List.ofFn_succ, List.sum_cons, List.sum_cons, Int.neg_add, ihk]
    simpa only [Int.neg_mul] using htail m (fun i => c i.succ * xs.getD i.succ.val 0)

theorem linComb_natAbs_le (m B : Nat) (c : Fin m → Int) (xs : List Int)
    (h : ∀ i : Fin m, (c i * xs.getD i.val 0).natAbs ≤ B) :
    (linComb m c xs).natAbs ≤ m * B := by
  induction m generalizing xs with
  | zero => simp [linComb]
  | succ m ih =>
    cases xs with
    | nil =>
      have h0 : ∀ (k : Nat) (g : Fin k → Int), (List.ofFn fun i : Fin k => g i * 0).sum = 0 := by
        intro k g
        induction k with
        | zero => rfl
        | succ k ihk => rw [List.ofFn_succ, List.sum_cons, Int.mul_zero, Int.zero_add]; exact ihk (fun i => g i.succ)
      unfold linComb; simp only [List.getD_nil]; rw [h0 (m + 1) c]; simp
    | cons y ys =>
      rw [linComb_succ]
      have h0 : (c 0 * y).natAbs ≤ B := h 0
      have hr := ih (fun i => c i.succ) ys (fun i => h i.succ)
      rw [Nat.add_mul, Nat.one_mul]; omega

theorem sumOver_seqs_linComb (P Q B : Nat) (U : List Int) (m : Nat)
    (c : Fin m → Int) (hcb : ∀ i : Fin m, ∀ x ∈ U, (c i * x).natAbs ≤ B) :
    sumOver (seqs U m) (fun xs => expW P Q (m * B) (linComb m c xs)) =
      (List.ofFn fun i : Fin m => sumOver U (fun x => expW P Q B (c i * x))).prod := by
  induction m with
  | zero => simp [seqs, linComb, expW]
  | succ m ih =>
    rw [sumOver_seqs_succ, List.ofFn_succ, List.prod_cons]
    have hstep : ∀ x ∈ U,
        sumOver (seqs U m) (fun xs => expW P Q ((m + 1) * B) (linComb (m + 1) c (x :: xs))) =
          expW P Q B (c 0 * x) *
            (List.ofFn fun i : Fin m => sumOver U (fun y => expW P Q B (c i.succ * y))).prod := by
      intro x hx
      have heq : sumOver (seqs U m) (fun xs => expW P Q ((m + 1) * B) (linComb (m + 1) c (x :: xs))) =
          sumOver (seqs U m) (fun xs => expW P Q B (c 0 * x) * expW P Q (m * B) (linComb m (fun i => c i.succ) xs)) := by
        apply sumOver_congr
        intro xs hxs
        rw [linComb_succ, show (m + 1) * B = B + m * B by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]]
        refine expW_add (hcb 0 x hx) (linComb_natAbs_le m B (fun i => c i.succ) xs fun i => ?_)
        obtain ⟨hl, hmem⟩ := mem_seqs hxs
        have hi : i.val < xs.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact hcb i.succ _ (hmem _ (List.getElem_mem hi))
      rw [heq, sumOver_mul_left, ih (fun i => c i.succ) (fun i y hy => hcb i.succ y hy)]
    rw [sumOver_congr hstep, sumOver_mul_right]

theorem prod_ofFn_le_pow {m M : Nat} {f : Fin m → Nat} (h : ∀ i, f i ≤ M) :
    (List.ofFn f).prod ≤ M ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, Nat.pow_succ, Nat.mul_comm (M ^ m) M]
    exact Nat.mul_le_mul (h 0) (ih fun i => h i.succ)

theorem MgfBound.linComb_of_each {P Q B m num den : Nat} {U : List Int} {c : Fin m → Int}
    (hcb : ∀ i : Fin m, ∀ x ∈ U, (c i * x).natAbs ≤ B)
    (heach : ∀ i : Fin m, MgfBound P Q B U (fun x => c i * x) num den) :
    MgfBound P Q (m * B) (seqs U m) (linComb m c) (num ^ m) (den ^ m) := by
  unfold MgfBound at heach ⊢
  rw [sumOver_seqs_linComb P Q B U m c hcb, length_seqs]
  have hprod : (List.ofFn fun i : Fin m => sumOver U (fun x => expW P Q B (c i * x))).prod * den ^ m =
      (List.ofFn fun i : Fin m => sumOver U (fun x => expW P Q B (c i * x)) * den).prod := by
    have haux : ∀ (r : Nat) (f : Fin r → Nat),
        (List.ofFn f).prod * den ^ r = (List.ofFn fun i => f i * den).prod := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro f
        rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Nat.pow_succ,
          ← ih (fun i => f i.succ)]
        ac_rfl
    exact haux m (fun i => sumOver U (fun x => expW P Q B (c i * x)))
  rw [hprod]
  have hle := prod_ofFn_le_pow (f := fun i : Fin m => sumOver U (fun x => expW P Q B (c i * x)) * den)
    (M := num * (U.length * (P ^ B * Q ^ B))) heach
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm B m] at hle
  exact hle

theorem sum_ofFn_mul (k d : Nat) (f : Fin (k * d) → Int) :
    (List.ofFn fun j : Fin k => (List.ofFn fun i : Fin d => f ⟨j.val * d + i.val, by
      have : (j.val + 1) * d ≤ k * d := Nat.mul_le_mul_right d j.isLt
      rw [Nat.add_mul, Nat.one_mul] at this; omega⟩).sum).sum =
    (List.ofFn f).sum := by
  have haux : ∀ (a b : Nat) (g : Fin (a + b) → Int),
      (List.ofFn g).sum =
        (List.ofFn fun i : Fin a => g ⟨i.val, by omega⟩).sum +
        (List.ofFn fun j : Fin b => g ⟨a + j.val, by omega⟩).sum := by
    intro a b
    induction a with
    | zero =>
      intro g
      simp only [List.ofFn_zero, List.sum_nil, Int.zero_add]
      apply congrArg List.sum; apply List.ext_getElem <;> simp
    | succ a iha =>
      intro g
      have hcons : List.ofFn g = g ⟨0, by omega⟩ :: List.ofFn (fun t : Fin (a + b) => g ⟨t.val + 1, by omega⟩) := by
        apply List.ext_getElem
        · simp; omega
        · intro i hi hi'
          cases i with | zero => simp | succ j => simp
      rw [hcons, List.sum_cons, List.ofFn_succ, List.sum_cons, iha (fun t => g ⟨t.val + 1, by omega⟩), Int.add_assoc]
      congr 2
      apply congrArg List.sum; apply List.ext_getElem
      · simp
      · intro i hi hi'; simp only [List.getElem_ofFn]; congr 1; apply Fin.ext; simp; omega
  induction k with
  | zero =>
    have hnil : List.ofFn f = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [hnil]; simp
  | succ k ih =>
    rw [List.ofFn_succ, List.sum_cons]
    have hlen : (k + 1) * d = d + k * d := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have h1 := haux d (k * d) (fun t => f ⟨t.val, by omega⟩)
    have heq : List.ofFn f = List.ofFn (fun t : Fin (d + k * d) => f ⟨t.val, by omega⟩) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi hi'; simp
    rw [heq, h1]
    congr 1
    · apply congrArg List.sum; apply List.ext_getElem
      · simp
      · intro i hi hi'; simp only [List.getElem_ofFn]; congr 1; apply Fin.ext; simp
    · rw [← ih (fun t => f ⟨d + t.val, by rw [Nat.add_mul, Nat.one_mul]; omega⟩)]
      apply congrArg List.sum; apply List.ext_getElem
      · simp
      · intro j hj hj'
        simp only [List.getElem_ofFn]
        apply congrArg List.sum; apply List.ext_getElem
        · simp
        · intro i hi hi'
          simp only [List.getElem_ofFn]
          congr 1; apply Fin.ext; simp only [Fin.val_succ]
          rw [Nat.add_mul, Nat.one_mul]; omega

/-! ### Fixed-point `O(log n)` certified rational power bounds -/

def S64 : Nat := 18446744073709551616
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b
def mulHi (S u v : Nat) : Nat := (u * v + S - 1) / S
def mulLo (S u v : Nat) : Nat := (u * v) / S

theorem ceilDiv_sound {b : Nat} (hb : 0 < b) (a : Nat) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have hdm := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm] at hdm; omega

theorem mulHi_sound {S : Nat} (hS : 0 < S) (u v : Nat) : u * v ≤ mulHi S u v * S :=
  ceilDiv_sound hS (u * v)

theorem mulLo_sound (S u v : Nat) : mulLo S u v * S ≤ u * v :=
  Nat.div_mul_le_self (u * v) S

theorem mulHi_rat {S a₁ b₁ u₁ a₂ b₂ u₂ : Nat} (hS : 0 < S)
    (h₁ : a₁ * S ≤ u₁ * b₁) (h₂ : a₂ * S ≤ u₂ * b₂) :
    (a₁ * a₂) * S ≤ mulHi S u₁ u₂ * (b₁ * b₂) := by
  apply Nat.le_of_mul_le_mul_right _ hS
  calc a₁ * a₂ * S * S = (a₁ * S) * (a₂ * S) := by ac_rfl
    _ ≤ (u₁ * b₁) * (u₂ * b₂) := Nat.mul_le_mul h₁ h₂
    _ = (u₁ * u₂) * (b₁ * b₂) := by ac_rfl
    _ ≤ (mulHi S u₁ u₂ * S) * (b₁ * b₂) := Nat.mul_le_mul_right _ (mulHi_sound hS u₁ u₂)
    _ = mulHi S u₁ u₂ * (b₁ * b₂) * S := by ac_rfl

theorem mulLo_rat {S a₁ b₁ l₁ a₂ b₂ l₂ : Nat} (hS : 0 < S)
    (h₁ : l₁ * b₁ ≤ a₁ * S) (h₂ : l₂ * b₂ ≤ a₂ * S) :
    mulLo S l₁ l₂ * (b₁ * b₂) ≤ (a₁ * a₂) * S := by
  apply Nat.le_of_mul_le_mul_right _ hS
  calc mulLo S l₁ l₂ * (b₁ * b₂) * S = (mulLo S l₁ l₂ * S) * (b₁ * b₂) := by ac_rfl
    _ ≤ (l₁ * l₂) * (b₁ * b₂) := Nat.mul_le_mul_right _ (mulLo_sound S l₁ l₂)
    _ = (l₁ * b₁) * (l₂ * b₂) := by ac_rfl
    _ ≤ (a₁ * S) * (a₂ * S) := Nat.mul_le_mul h₁ h₂
    _ = a₁ * a₂ * S * S := by ac_rfl

def fpPowHi (S base : Nat) : Nat → Nat → Nat
  | 0, _ => S
  | fuel + 1, m =>
    let h := fpPowHi S base fuel (m / 2)
    let sq := mulHi S h h
    if m % 2 = 1 then mulHi S sq base else sq

def fpPowLo (S base : Nat) : Nat → Nat → Nat
  | 0, _ => S
  | fuel + 1, m =>
    let h := fpPowLo S base fuel (m / 2)
    let sq := mulLo S h h
    if m % 2 = 1 then mulLo S sq base else sq

theorem fpPowHi_sound {S a b base : Nat} (hS : 0 < S) (hbase : a * S ≤ base * b) :
    ∀ (fuel m : Nat), m < 2 ^ fuel → a ^ m * S ≤ fpPowHi S base fuel m * b ^ m
  | 0, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0; simp [fpPowHi]
  | fuel + 1, m, hm => by
    have ih := fpPowHi_sound hS hbase fuel (m / 2) (by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
      omega)
    have hsq := mulHi_rat hS ih ih
    simp only [fpPowHi]
    have hpow2 : ∀ x : Nat, x ^ (m / 2) * x ^ (m / 2) = x ^ (2 * (m / 2)) := fun x => by
      rw [← Nat.pow_add, Nat.two_mul]
    rw [hpow2 a, hpow2 b] at hsq
    by_cases hodd : m % 2 = 1
    · rw [ite_eq_left hodd]
      have hmul := mulHi_rat hS hsq hbase
      have hm' : (2 * (m / 2)).succ = m := by omega
      rwa [← Nat.pow_succ, ← Nat.pow_succ, hm'] at hmul
    · rw [ite_eq_right hodd]
      have hm' : 2 * (m / 2) = m := by omega
      rwa [hm'] at hsq

theorem fpPowLo_sound {S a b base : Nat} (hS : 0 < S) (hbase : base * b ≤ a * S) :
    ∀ (fuel m : Nat), m < 2 ^ fuel → fpPowLo S base fuel m * b ^ m ≤ a ^ m * S
  | 0, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0; simp [fpPowLo]
  | fuel + 1, m, hm => by
    have ih := fpPowLo_sound hS hbase fuel (m / 2) (by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
      omega)
    have hsq := mulLo_rat hS ih ih
    simp only [fpPowLo]
    have hpow2 : ∀ x : Nat, x ^ (m / 2) * x ^ (m / 2) = x ^ (2 * (m / 2)) := fun x => by
      rw [← Nat.pow_add, Nat.two_mul]
    rw [hpow2 a, hpow2 b] at hsq
    by_cases hodd : m % 2 = 1
    · rw [ite_eq_left hodd]
      have hmul := mulLo_rat hS hsq hbase
      have hm' : (2 * (m / 2)).succ = m := by omega
      rwa [← Nat.pow_succ, ← Nat.pow_succ, hm'] at hmul
    · rw [ite_eq_right hodd]
      have hm' : 2 * (m / 2) = m := by omega
      rwa [hm'] at hsq

theorem MgfBound.tail_of_fp {α : Type} {P Q B τ S numHi fuel bits : Nat}
    (hQ : 0 < Q) (hQP : Q ≤ P) (hS : 0 < S) (hτB : τ ≤ B) (hfuel : τ < 2 ^ fuel)
    {Ω : List α} {f : α → Int}
    (hb : ∀ ω ∈ Ω, (f ω).natAbs ≤ B)
    (hpos : MgfBound P Q B Ω f numHi S)
    (hneg : MgfBound P Q B Ω (fun ω => -f ω) numHi S)
    (hcert : 2 * 2 ^ bits * numHi ≤ fpPowLo S ((P * S) / Q) fuel τ) :
    Ω.countP (fun ω => decide (τ ≤ (f ω).natAbs)) * 2 ^ bits ≤ Ω.length := by
  have htail := MgfBound.tail_le hQ hQP hτB hb hpos hneg
  have hbase : ((P * S) / Q) * Q ≤ P * S := Nat.div_mul_le_self (P * S) Q
  have hlo : fpPowLo S ((P * S) / Q) fuel τ * Q ^ τ ≤ P ^ τ * S :=
    fpPowLo_sound hS hbase fuel τ hfuel
  have hPQτ : 0 < P ^ τ * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  apply Nat.le_of_mul_le_mul_right _ hPQτ
  calc Ω.countP (fun ω => decide (τ ≤ (f ω).natAbs)) * 2 ^ bits * (P ^ τ * S)
      = Ω.countP (fun ω => decide (τ ≤ (f ω).natAbs)) * (P ^ τ * S) * 2 ^ bits := by ac_rfl
    _ ≤ (2 * Q ^ τ * numHi * Ω.length) * 2 ^ bits := Nat.mul_le_mul_right _ htail
    _ = (2 * 2 ^ bits * numHi) * Q ^ τ * Ω.length := by ac_rfl
    _ ≤ fpPowLo S ((P * S) / Q) fuel τ * Q ^ τ * Ω.length :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcert)
    _ ≤ (P ^ τ * S) * Ω.length := Nat.mul_le_mul_right _ hlo
    _ = Ω.length * (P ^ τ * S) := by ac_rfl

/-- Concrete symmetric discrete distribution: sum of `m` i.i.d. `±step` Rademacher draws
(exact variance `m * step^2`). -/
def rademacherStep (step : Nat) : List Int := [-(step : Int), (step : Int)]
def rademacherDist (m step : Nat) : List Int := (seqs (rademacherStep step) m).map List.sum

theorem rademacherStep_symm (step : Nat) : Symm (rademacherStep step) :=
  symm_of_rev _ (by simp [rademacherStep])

theorem rademacherDist_symm (m step : Nat) : Symm (rademacherDist m step) :=
  (rademacherStep_symm step).seqs_sum m

theorem rademacherDist_bound (m step : Nat) :
    ∀ x ∈ rademacherDist m step, x.natAbs ≤ m * step := by
  intro x hx
  obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hl, hm⟩ := mem_seqs hxs
  have hsum : ∀ (ys : List Int), (∀ y ∈ ys, y.natAbs ≤ step) → ys.sum.natAbs ≤ ys.length * step := by
    intro ys
    induction ys with
    | nil => intro _; simp
    | cons y ys ih =>
      intro hy
      have h0 := hy y (by simp)
      have hr := ih fun z hz => hy z (by simp [hz])
      rw [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have := hsum xs fun y hy => by
    have hmem := hm y hy
    simp only [rademacherStep, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> omega
  rwa [hl] at this

theorem rademacherDist_mgf_of_fp {P Q S scaleC step m fuelStep fuelM : Nat}
    (hQ : 0 < Q) (hQP : Q ≤ P) (hS : 0 < S)
    (hfs : scaleC * step < 2 ^ fuelStep) (hfm : m < 2 ^ fuelM) :
    let rHi := ceilDiv (P * S) Q
    let invHi := ceilDiv (Q * S) P
    let stepHi := ceilDiv (fpPowHi S rHi fuelStep (scaleC * step) +
      fpPowHi S invHi fuelStep (scaleC * step)) 2
    MgfBound P Q (m * (scaleC * step)) (rademacherDist m step)
      (fun x => (scaleC : Int) * x) (fpPowHi S stepHi fuelM m) S := by
  intro rHi invHi stepHi
  have hP : 0 < P := by omega
  have hrHi : P * S ≤ rHi * Q := ceilDiv_sound hQ (P * S)
  have hinvHi : Q * S ≤ invHi * P := ceilDiv_sound hP (Q * S)
  have hpos := fpPowHi_sound hS hrHi fuelStep (scaleC * step) hfs
  have hneg := fpPowHi_sound hS hinvHi fuelStep (scaleC * step) hfs
  let a := scaleC * step
  have h1step : MgfBound P Q a (rademacherStep step) (fun x => (scaleC : Int) * x) stepHi S := by
    unfold MgfBound
    simp only [rademacherStep, sumOver_cons, sumOver_nil, Nat.add_zero, List.length_cons, List.length_nil]
    have hmul : (scaleC : Int) * (step : Int) = (a : Int) := by
      change (scaleC : Int) * (step : Int) = ((scaleC * step : Nat) : Int)
      exact (Int.natCast_mul scaleC step).symm
    have e1 : expW P Q a ((scaleC : Int) * -(step : Int)) = Q ^ (2 * a) := by
      unfold expW
      rw [Int.mul_neg, hmul]
      have h1 : (-(a : Int) + ↑a).toNat = 0 := by omega
      have h2 : (↑a - -(a : Int)).toNat = 2 * a := by omega
      rw [h1, h2, Nat.pow_zero, Nat.one_mul]
    have e2 : expW P Q a ((scaleC : Int) * (step : Int)) = P ^ (2 * a) := by
      unfold expW
      rw [hmul]
      have h1 : ((a : Int) + ↑a).toNat = 2 * a := by omega
      have h2 : (↑a - (a : Int)).toNat = 0 := by omega
      rw [h1, h2, Nat.pow_zero, Nat.mul_one]
    rw [e1, e2]
    have hq2 : Q ^ (2 * a) * S ≤ fpPowHi S invHi fuelStep a * (P ^ a * Q ^ a) := by
      rw [Nat.two_mul, Nat.pow_add]
      calc Q ^ a * Q ^ a * S = (Q ^ a * S) * Q ^ a := by ac_rfl
        _ ≤ (fpPowHi S invHi fuelStep a * P ^ a) * Q ^ a := Nat.mul_le_mul_right _ hneg
        _ = fpPowHi S invHi fuelStep a * (P ^ a * Q ^ a) := by ac_rfl
    have hp2 : P ^ (2 * a) * S ≤ fpPowHi S rHi fuelStep a * (P ^ a * Q ^ a) := by
      rw [Nat.two_mul, Nat.pow_add]
      calc P ^ a * P ^ a * S = (P ^ a * S) * P ^ a := by ac_rfl
        _ ≤ (fpPowHi S rHi fuelStep a * Q ^ a) * P ^ a := Nat.mul_le_mul_right _ hpos
        _ = fpPowHi S rHi fuelStep a * (P ^ a * Q ^ a) := by ac_rfl
    have hsum : (Q ^ (2 * a) + P ^ (2 * a)) * S ≤
        (fpPowHi S rHi fuelStep a + fpPowHi S invHi fuelStep a) * (P ^ a * Q ^ a) := by
      rw [Nat.add_mul, Nat.add_mul]
      omega
    have hstep : fpPowHi S rHi fuelStep a + fpPowHi S invHi fuelStep a ≤ stepHi * 2 :=
      ceilDiv_sound (by decide : 0 < 2) _
    calc (Q ^ (2 * a) + P ^ (2 * a)) * S
        ≤ (fpPowHi S rHi fuelStep a + fpPowHi S invHi fuelStep a) * (P ^ a * Q ^ a) := hsum
      _ ≤ (stepHi * 2) * (P ^ a * Q ^ a) := Nat.mul_le_mul_right _ hstep
      _ = stepHi * (2 * (P ^ a * Q ^ a)) := by ac_rfl
  have hlin := MgfBound.linComb_of_each (c := fun _ : Fin m => (scaleC : Int))
    (U := rademacherStep step) (B := a)
    (fun _ x hx => by
      simp only [rademacherStep, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]; exact Nat.le_refl a
      · rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]; exact Nat.le_refl a)
    (fun _ => h1step)
  have heq : MgfBound P Q (m * a) (rademacherDist m step) (fun x => (scaleC : Int) * x)
      (stepHi ^ m) (S ^ m) := by
    unfold MgfBound at hlin ⊢
    unfold rademacherDist
    rw [sumOver_map, List.length_map]
    have hcongr : sumOver (seqs (rademacherStep step) m) (fun xs => expW P Q (m * a) ((scaleC : Int) * xs.sum)) =
        sumOver (seqs (rademacherStep step) m) (fun xs => expW P Q (m * a) (linComb m (fun _ => (scaleC : Int)) xs)) := by
      apply sumOver_congr
      intro xs hxs
      obtain ⟨hl, _⟩ := mem_seqs hxs
      congr 1
      have haux : ∀ (r : Nat) (ys : List Int), ys.length = r →
          (scaleC : Int) * ys.sum = linComb r (fun _ => (scaleC : Int)) ys := by
        intro r
        induction r with
        | zero =>
          intro ys hyl; cases ys with | nil => simp [linComb] | cons _ _ => simp at hyl
        | succ r ih =>
          intro ys hyl
          cases ys with
          | nil => simp at hyl
          | cons y ys =>
            rw [linComb_succ, List.sum_cons, Int.mul_add]
            congr 1
            exact ih ys (by simp at hyl; exact hyl)
      exact haux m xs hl
    rwa [hcongr]
  have hpow : stepHi ^ m * S ≤ fpPowHi S stepHi fuelM m * S ^ m :=
    fpPowHi_sound hS (Nat.le_refl _) fuelM m hfm
  exact heq.of_rat (Nat.pow_pos hS) hpow

#assert_std_axioms sumOver_inj_le countP_any_uniform_le countP_seqs_coord prod_ofFn_inv
  expW_add expW_cosh_abs_mono symm_of_rev Symm.seqs_sum Symm.scale_le
  MgfBound.add MgfBound.tail_le MgfBound.linComb_of_each MgfBound.tail_of_fp
  fpPowHi_sound fpPowLo_sound rademacherDist_symm rademacherDist_bound rademacherDist_mgf_of_fp
end Tail

/-! ## Exact `c₁` rounding distribution & failure probability bounds for all 12 shipped setups -/

namespace WrapTail
open Tail

def roundErr (q scale : Nat) (x : Int) : Int :=
  center q (expand q scale (compress q scale x) - x)

private theorem center_sub_mod (q : Nat) (v x : Int) :
    center q (v - x) = center q (v - x % (q : Int)) := by
  unfold center
  rw [Int.add_emod, Int.add_emod (v - x % _), Int.sub_emod_emod]

/-- Exact worst-case `c₁` compression rounding error for every odd `q = 4*M + 1` and even `scale ≥ 2`. -/
theorem c1_round_bound {M scale : Nat} (hM : 4 ≤ M) (hscale : 2 ≤ scale)
    (heven : scale % 2 = 0) (hle : 2 * scale ≤ 4 * M + 1) (x : Int) :
    (roundErr (4 * M + 1) scale x).natAbs ≤ (2 * M + scale / 2) / scale := by
  unfold roundErr
  generalize hq : 4 * M + 1 = q
  rw [center_sub_mod]
  have hqpos : (0 : Int) < q := by omega
  have hlo : 0 ≤ x % (q : Int) := Int.emod_nonneg x (by omega)
  have hhi : x % (q : Int) < q := Int.emod_lt_of_pos x hqpos
  unfold compress
  generalize hy : x % (q : Int) = y at hlo hhi ⊢
  generalize hyn : y.toNat = yn
  have hyn_eq : (yn : Int) = y := hyn ▸ Int.toNat_of_nonneg hlo
  have hyn_lt : yn < q := by omega
  have hq2 : q / 2 = 2 * M := by omega
  generalize hz : (yn * scale + q / 2) / q = z
  have hz_dm : q * z + (yn * scale + q / 2) % q = yn * scale + q / 2 := hz ▸ Nat.div_add_mod _ _
  have hz_mod : (yn * scale + q / 2) % q < q := Nat.mod_lt _ (by omega)
  have hz_lo : z * q ≤ yn * scale + 2 * M := by rw [Nat.mul_comm]; omega
  have hz_hi : yn * scale + 2 * M < z * q + q := by rw [Nat.mul_comm z q]; omega
  have hz_le : z ≤ scale := by
    have h1 : yn * scale + 2 * M < (scale + 1) * q := by
      have h1a : (yn + 1) * scale ≤ q * scale := Nat.mul_le_mul_right scale hyn_lt
      have h1b : (yn + 1) * scale = yn * scale + scale := by rw [Nat.add_mul, Nat.one_mul]
      have h1c : (scale + 1) * q = scale * q + q := by rw [Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_comm q scale] at h1a
      omega
    have h2 : z * q < (scale + 1) * q := Nat.lt_of_le_of_lt hz_lo h1
    exact Nat.le_of_not_lt fun hgt => by
      have hge : scale + 1 ≤ z := hgt
      have := Nat.mul_le_mul_right q hge
      omega
  generalize hR : (2 * M + scale / 2) / scale = R
  have hR_lt : R < 2 * M := by
    have h1 : 2 * M + scale / 2 < 2 * M * scale := by
      have := Nat.mul_le_mul_left (2 * M) hscale
      omega
    have h2 : R * scale ≤ 2 * M + scale / 2 := by rw [Nat.mul_comm]; exact hR ▸ Nat.mul_div_le _ _
    exact Nat.lt_of_not_ge fun hge => by
      have := Nat.mul_le_mul_right scale hge
      omega
  by_cases hlt : z < scale
  · rw [Nat.mod_eq_of_lt hlt]
    unfold expand
    generalize hnum : z * q + scale / 2 - 1 + (z * q / scale) % 2 = num
    generalize hu : num / scale = u
    have hu_dm : scale * u + num % scale = num := hu ▸ Nat.div_add_mod _ _
    have hu_mod : num % scale < scale := Nat.mod_lt _ (by omega)
    have hbit : (z * q / scale) % 2 ≤ 1 := by omega
    have hu_lo : u * scale ≤ z * q + scale / 2 := by rw [Nat.mul_comm u scale]; omega
    have hu_hi : z * q ≤ u * scale + scale / 2 := by rw [Nat.mul_comm u scale]; omega
    have hdiff_hi : (u : Int) - y ≤ R := by
      by_cases huy : yn ≤ u
      · have h1 : (u - yn) * scale ≤ 2 * M + scale / 2 := by rw [Nat.sub_mul]; omega
        have h2 : u - yn ≤ R := hR ▸ (Nat.le_div_iff_mul_le (by omega)).mpr h1
        omega
      · omega
    have hdiff_lo : -(R : Int) ≤ (u : Int) - y := by
      by_cases hyu : u ≤ yn
      · have h1 : (yn - u) * scale ≤ 2 * M + scale / 2 := by rw [Nat.sub_mul]; omega
        have h2 : yn - u ≤ R := hR ▸ (Nat.le_div_iff_mul_le (by omega)).mpr h1
        omega
      · omega
    rw [center_small (q := q) (y := (u : Int) - y) rfl (by omega) (by omega)]
    omega
  · have hzeq : z = scale := by omega
    rw [hzeq, Nat.mod_self]
    have hex0 : expand q scale 0 = 0 := by
      unfold expand
      have h0 : (0 * q + scale / 2 - 1 + 0 * q / scale % 2) / scale = 0 := by
        simp only [Nat.zero_mul, Nat.zero_add, Nat.zero_div, Nat.zero_mod, Nat.add_zero]
        exact Nat.div_eq_of_lt (by omega)
      exact congrArg (fun n : Nat => (n : Int)) h0
    rw [hex0]
    have hqy : (q - yn) * scale ≤ 2 * M + scale / 2 := by
      rw [hzeq, Nat.mul_comm] at hz_lo
      rw [Nat.sub_mul]; omega
    have hqy_le : q - yn ≤ R := hR ▸ (Nat.le_div_iff_mul_le (by omega)).mpr hqy
    have hmod : ((0 : Int) - y) % (q : Int) = ((q : Int) - y) % (q : Int) := by
      have : (0 : Int) - y = ((q : Int) - y) - q := by omega
      rw [this, Int.sub_emod_right]
    rw [center_small (q := q) (y := (q : Int) - y) hmod (by omega) (by omega)]
    omega

/-- `(compress q scale x, roundErr q scale x)` is injective on `x ∈ {0, …, q - 1}`. -/
theorem roundErr_inj {q scale x₁ x₂ : Nat} (hx₁ : x₁ < q) (hx₂ : x₂ < q)
    (hc : compress q scale (x₁ : Int) = compress q scale (x₂ : Int))
    (he : roundErr q scale (x₁ : Int) = roundErr q scale (x₂ : Int)) : x₁ = x₂ := by
  unfold roundErr at he
  rw [hc] at he
  let v := expand q scale (compress q scale (x₂ : Int))
  have hm₁ := center_mod q v (x₁ : Int)
  have hm₂ := center_mod q v (x₂ : Int)
  have heq : (v - (x₁ : Int)) % (q : Int) = (v - (x₂ : Int)) % (q : Int) := by
    have e1 := center_mod q (v - (x₁ : Int)) 0
    have e2 := center_mod q (v - (x₂ : Int)) 0
    simp only [Int.zero_add, Int.sub_zero] at e1 e2
    rw [← e1, ← e2, he]
  have hsub : ((x₁ : Int) - (x₂ : Int)) % (q : Int) = 0 := by
    have : (x₁ : Int) - (x₂ : Int) = (v - (x₂ : Int)) - (v - (x₁ : Int)) := by omega
    rw [this, Int.sub_emod, heq, Int.sub_self, Int.zero_emod]
  have hx1m : (x₁ : Int) % (q : Int) = (x₁ : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  have hx2m : (x₂ : Int) % (q : Int) = (x₂ : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  have : ((x₁ : Int) - (x₂ : Int)) % (q : Int) = ((x₁ : Int) % (q : Int) - (x₂ : Int) % (q : Int)) % (q : Int) :=
    Int.sub_emod _ _ _
  have h1 : (x₁ : Int) % (q : Int) = (x₂ : Int) % (q : Int) := by
    have hq0 : (q : Int) ≠ 0 := by omega
    have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub
    exact this
  rw [hx1m, hx2m] at h1
  omega

/-- Exact pigeonhole bound over all `q` residues: each bucket `v < scale` hits every error in `[-R, R]` at most once. -/
theorem sumOver_roundErr_le {q scale R : Nat} (hscale : 0 < scale)
    (hb : ∀ x : Nat, x < q → (roundErr q scale (x : Int)).natAbs ≤ R) (g : Int → Nat) :
    sumOver (List.range q) (fun x => g (roundErr q scale (x : Int))) ≤
      scale * (g 0 + sumOver (List.range R) (fun j => g (j + 1 : Int) + g (-((j + 1 : Int))))) := by
  let errs : List Int := 0 :: (List.range R).flatMap fun j => [((j + 1 : Nat) : Int), -((j + 1 : Nat) : Int)]
  let B := pairSpace (List.range scale) errs
  have hle := sumOver_inj_le (φ := fun x : Nat => (compress q scale (x : Int), roundErr q scale (x : Int)))
    (F := fun p : Nat × Int => g p.2) (List.range q) B List.nodup_range ?_ ?_
  · have hB : sumOver B (fun p => g p.2) =
        scale * (g 0 + sumOver (List.range R) (fun j => g (j + 1 : Int) + g (-((j + 1 : Int))))) := by
      have h1 : sumOver B (fun p => g p.2) = sumOver B (fun p => 1 * g p.2) :=
        sumOver_congr fun _ _ => (Nat.one_mul _).symm
      have hsp := sumOver_pairSpace (List.range scale) errs (fun _ => 1) g
      rw [h1, hsp, sumOver_const, List.length_range, Nat.mul_one]
      congr 1
      simp only [errs, sumOver_cons, sumOver_flatMap, sumOver_nil, Nat.add_zero]
      rfl
    rwa [hB] at hle
  · intro x hx
    have hxq : x < q := List.mem_range.mp hx
    rw [mem_pairSpace]
    refine ⟨List.mem_range.mpr (Nat.mod_lt _ hscale), ?_⟩
    have hrb := hb x hxq
    let e := roundErr q scale (x : Int)
    simp only [errs, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false]
    by_cases he0 : e = 0
    · exact Or.inl he0
    · refine Or.inr ⟨e.natAbs - 1, by omega, ?_⟩
      by_cases hpos : 0 < e
      · left; omega
      · right; omega
  · intro x₁ hx₁ x₂ hx₂ heq
    have := Prod.mk.inj heq
    exact roundErr_inj (List.mem_range.mp hx₁) (List.mem_range.mp hx₂) this.1 this.2

/-- 32-bucket Riemann upper bound on the exact `Z_q` rounding distribution's MGF for any `|a| ≤ 4`. -/
theorem roundErr_mgf_of_fp {P Q S q scale R w : Nat}
    (hQ : 0 < Q) (hQP : Q ≤ P) (hS : 0 < S) (hq : 0 < q) (hscale : 0 < scale)
    (hRw : R ≤ 32 * w) (hf18 : 4 * (32 * w) < 2 ^ 18)
    (hb : ∀ x : Nat, x < q → (roundErr q scale (x : Int)).natAbs ≤ R)
    {a : Int} (ha : a.natAbs ≤ 4) :
    let rHi := ceilDiv (P * S) Q
    let invHi := ceilDiv (Q * S) P
    let riemSum := S + ((List.range 32).map fun j =>
      w * (fpPowHi S rHi 18 (4 * (j + 1) * w) + fpPowHi S invHi 18 (4 * (j + 1) * w))).sum
    let mgfRound := ceilDiv (scale * riemSum) q
    MgfBound P Q (4 * (32 * w)) ((List.range q).map fun x : Nat => roundErr q scale (x : Int))
      (fun e => a * e) mgfRound S := by
  intro rHi invHi riemSum mgfRound
  have hP : 0 < P := by omega
  have hrHi : P * S ≤ rHi * Q := ceilDiv_sound hQ (P * S)
  have hinvHi : Q * S ≤ invHi * P := ceilDiv_sound hP (Q * S)
  let B := 4 * (32 * w)
  unfold MgfBound
  rw [sumOver_map, List.length_map, List.length_range]
  have hpig := sumOver_roundErr_le hscale hb (fun e => expW P Q B (a * e))
  have h0 : expW P Q B (a * 0) = P ^ B * Q ^ B := by rw [Int.mul_zero, expW_zero]
  have hrange_le :
      sumOver (List.range R) (fun k => expW P Q B (a * (k + 1 : Int)) + expW P Q B (a * -((k + 1 : Int)))) ≤
      sumOver (List.range (32 * w)) (fun k => expW P Q B (a * (k + 1 : Int)) + expW P Q B (a * -((k + 1 : Int)))) := by
    have hsplit : List.range (32 * w) = List.range R ++ (List.range (32 * w - R)).map (R + ·) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi hi'
        rw [List.getElem_range]
        by_cases h : i < R
        · rw [List.getElem_append_left (by simp [h]), List.getElem_range]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_map, List.getElem_range, List.length_range]
          omega
    rw [hsplit, sumOver_append]
    exact Nat.le_add_right _ _
  have hblocks :
      sumOver (List.range (32 * w)) (fun k => expW P Q B (a * (k + 1 : Int)) + expW P Q B (a * -((k + 1 : Int)))) ≤
      sumOver (List.range 32) (fun j => w * (expW P Q B ((4 * (j + 1) * w : Nat) : Int) +
        expW P Q B (-((4 * (j + 1) * w : Nat) : Int)))) := by
    have hpart : ∀ n : Nat, ∀ F : Nat → Nat,
        sumOver (List.range (n * w)) F = sumOver (List.range n) (fun j => sumOver (List.range w) (fun t => F (j * w + t))) := by
      intro n F
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.add_mul, Nat.one_mul, List.range_succ, sumOver_append, sumOver_cons, sumOver_nil, Nat.add_zero, ← ih]
        have hsp : List.range (n * w + w) = List.range (n * w) ++ (List.range w).map (n * w + ·) := by
          apply List.ext_getElem
          · simp
          · intro i hi hi'
            rw [List.getElem_range]
            by_cases h : i < n * w
            · rw [List.getElem_append_left (by simp [h]), List.getElem_range]
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.getElem_map, List.getElem_range, List.length_range]
              omega
        rw [hsp, sumOver_append, sumOver_map]
    rw [hpart 32]
    apply sumOver_le
    intro j hj
    have hj32 : j < 32 := List.mem_range.mp hj
    have hinner : sumOver (List.range w) (fun t =>
        expW P Q B (a * (↑(j * w + t) + 1 : Int)) + expW P Q B (a * -(↑(j * w + t) + 1 : Int))) ≤
        sumOver (List.range w) (fun _ =>
          expW P Q B ((4 * (j + 1) * w : Nat) : Int) + expW P Q B (-((4 * (j + 1) * w : Nat) : Int))) := by
      apply sumOver_le
      intro t ht
      have htw : t < w := List.mem_range.mp ht
      rw [Int.mul_neg]
      apply expW_cosh_abs_mono hQP
      · rw [Int.natAbs_mul, Int.natAbs_natCast]
        have hkt : ((j * w + t : Nat) + 1 : Int).natAbs = j * w + t + 1 := by omega
        rw [hkt]
        have h1 : j * w + t + 1 ≤ (j + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
        calc a.natAbs * (j * w + t + 1) ≤ 4 * (j * w + t + 1) := Nat.mul_le_mul_right _ ha
          _ ≤ 4 * ((j + 1) * w) := Nat.mul_le_mul_left 4 h1
          _ = 4 * (j + 1) * w := by rw [Nat.mul_assoc]
      · rw [Int.natAbs_natCast]
        have : (j + 1) * w ≤ 32 * w := Nat.mul_le_mul_right w hj32
        have : 4 * ((j + 1) * w) ≤ 4 * (32 * w) := Nat.mul_le_mul_left 4 this
        rw [← Nat.mul_assoc] at this
        exact this
    simpa [sumOver_const] using hinner
  have hterm_fp : ∀ j ∈ List.range 32,
      (expW P Q B ((4 * (j + 1) * w : Nat) : Int) + expW P Q B (-((4 * (j + 1) * w : Nat) : Int))) * S ≤
        (fpPowHi S rHi 18 (4 * (j + 1) * w) + fpPowHi S invHi 18 (4 * (j + 1) * w)) * (P ^ B * Q ^ B) := by
    intro j hj
    have hj32 : j < 32 := List.mem_range.mp hj
    let m := 4 * (j + 1) * w
    have hmB : m ≤ B := by
      have : (j + 1) * w ≤ 32 * w := Nat.mul_le_mul_right w hj32
      have : 4 * ((j + 1) * w) ≤ 4 * (32 * w) := Nat.mul_le_mul_left 4 this
      rwa [← Nat.mul_assoc] at this
    have hm18 : m < 2 ^ 18 := Nat.lt_of_le_of_lt hmB hf18
    have hp := fpPowHi_sound hS hrHi 18 m hm18
    have hn := fpPowHi_sound hS hinvHi 18 m hm18
    have he1 : expW P Q B (m : Int) * S ≤ fpPowHi S rHi 18 m * (P ^ B * Q ^ B) := by
      unfold expW
      have e1 : ((m : Int) + ↑B).toNat = B + m := by omega
      have e2 : (↑B - (m : Int)).toNat = B - m := by omega
      rw [e1, e2, Nat.pow_add]
      have hqm : Q ^ (B - m) * Q ^ m = Q ^ B := by rw [← Nat.pow_add, Nat.sub_add_cancel hmB]
      calc P ^ B * P ^ m * Q ^ (B - m) * S = P ^ B * Q ^ (B - m) * (P ^ m * S) := by ac_rfl
        _ ≤ P ^ B * Q ^ (B - m) * (fpPowHi S rHi 18 m * Q ^ m) := Nat.mul_le_mul_left _ hp
        _ = fpPowHi S rHi 18 m * (P ^ B * (Q ^ (B - m) * Q ^ m)) := by ac_rfl
        _ = fpPowHi S rHi 18 m * (P ^ B * Q ^ B) := by rw [hqm]
    have he2 : expW P Q B (-(m : Int)) * S ≤ fpPowHi S invHi 18 m * (P ^ B * Q ^ B) := by
      unfold expW
      have e1 : (-(m : Int) + ↑B).toNat = B - m := by omega
      have e2 : (↑B - -(m : Int)).toNat = B + m := by omega
      rw [e1, e2, Nat.pow_add]
      have hpm : P ^ (B - m) * P ^ m = P ^ B := by rw [← Nat.pow_add, Nat.sub_add_cancel hmB]
      calc P ^ (B - m) * (Q ^ B * Q ^ m) * S = P ^ (B - m) * Q ^ B * (Q ^ m * S) := by ac_rfl
        _ ≤ P ^ (B - m) * Q ^ B * (fpPowHi S invHi 18 m * P ^ m) := Nat.mul_le_mul_left _ hn
        _ = fpPowHi S invHi 18 m * ((P ^ (B - m) * P ^ m) * Q ^ B) := by ac_rfl
        _ = fpPowHi S invHi 18 m * (P ^ B * Q ^ B) := by rw [hpm]
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add he1 he2
  have hriem :
      (expW P Q B (a * 0) + sumOver (List.range R)
        (fun k => expW P Q B (a * (k + 1 : Int)) + expW P Q B (a * -((k + 1 : Int))))) * S ≤
      riemSum * (P ^ B * Q ^ B) := by
    have hsum_le :
        sumOver (List.range 32) (fun j => w * (expW P Q B ((4 * (j + 1) * w : Nat) : Int) +
          expW P Q B (-((4 * (j + 1) * w : Nat) : Int)))) * S ≤
        sumOver (List.range 32) (fun j =>
          w * (fpPowHi S rHi 18 (4 * (j + 1) * w) + fpPowHi S invHi 18 (4 * (j + 1) * w))) * (P ^ B * Q ^ B) := by
      rw [← sumOver_mul_right, ← sumOver_mul_right]
      apply sumOver_le
      intro j hj
      calc w * (expW P Q B ((4 * (j + 1) * w : Nat) : Int) +
              expW P Q B (-((4 * (j + 1) * w : Nat) : Int))) * S
          = w * ((expW P Q B ((4 * (j + 1) * w : Nat) : Int) +
              expW P Q B (-((4 * (j + 1) * w : Nat) : Int))) * S) := by rw [Nat.mul_assoc]
        _ ≤ w * ((fpPowHi S rHi 18 (4 * (j + 1) * w) + fpPowHi S invHi 18 (4 * (j + 1) * w)) *
              (P ^ B * Q ^ B)) := Nat.mul_le_mul_left w (hterm_fp j hj)
        _ = w * (fpPowHi S rHi 18 (4 * (j + 1) * w) + fpPowHi S invHi 18 (4 * (j + 1) * w)) *
              (P ^ B * Q ^ B) := by rw [← Nat.mul_assoc]
    have h3 : P ^ B * Q ^ B * S + sumOver (List.range 32) (fun j =>
          w * (fpPowHi S rHi 18 (4 * (j + 1) * w) + fpPowHi S invHi 18 (4 * (j + 1) * w))) *
          (P ^ B * Q ^ B) = riemSum * (P ^ B * Q ^ B) := by
      have hriem_eq : riemSum = S + sumOver (List.range 32) (fun j =>
          w * (fpPowHi S rHi 18 (4 * (j + 1) * w) + fpPowHi S invHi 18 (4 * (j + 1) * w))) := rfl
      rw [hriem_eq, Nat.add_mul, Nat.mul_comm (P ^ B * Q ^ B) S]
    rw [h0]
    calc (P ^ B * Q ^ B + sumOver (List.range R)
            (fun k => expW P Q B (a * (k + 1 : Int)) + expW P Q B (a * -((k + 1 : Int))))) * S
        = P ^ B * Q ^ B * S + sumOver (List.range R)
            (fun k => expW P Q B (a * (k + 1 : Int)) + expW P Q B (a * -((k + 1 : Int)))) * S :=
          Nat.add_mul _ _ _
      _ ≤ P ^ B * Q ^ B * S + sumOver (List.range 32) (fun j =>
            w * (expW P Q B ((4 * (j + 1) * w : Nat) : Int) +
              expW P Q B (-((4 * (j + 1) * w : Nat) : Int)))) * S :=
          Nat.add_le_add_left (Nat.mul_le_mul_right S (Nat.le_trans hrange_le hblocks)) _
      _ ≤ P ^ B * Q ^ B * S + sumOver (List.range 32) (fun j =>
            w * (fpPowHi S rHi 18 (4 * (j + 1) * w) + fpPowHi S invHi 18 (4 * (j + 1) * w))) *
            (P ^ B * Q ^ B) := Nat.add_le_add_left hsum_le _
      _ = riemSum * (P ^ B * Q ^ B) := h3
  have hmgf : scale * riemSum ≤ mgfRound * q := ceilDiv_sound hq (scale * riemSum)
  calc sumOver (List.range q) (fun x => expW P Q B (a * roundErr q scale (x : Int))) * S
      ≤ scale * (expW P Q B (a * 0) + sumOver (List.range R)
          (fun k => expW P Q B (a * (k + 1 : Int)) + expW P Q B (a * -((k + 1 : Int))))) * S :=
        Nat.mul_le_mul_right S hpig
    _ = scale * ((expW P Q B (a * 0) + sumOver (List.range R)
          (fun k => expW P Q B (a * (k + 1 : Int)) + expW P Q B (a * -((k + 1 : Int))))) * S) := by
        rw [Nat.mul_assoc]
    _ ≤ scale * (riemSum * (P ^ B * Q ^ B)) := Nat.mul_le_mul_left scale hriem
    _ = (scale * riemSum) * (P ^ B * Q ^ B) := by rw [Nat.mul_assoc]
    _ ≤ (mgfRound * q) * (P ^ B * Q ^ B) := Nat.mul_le_mul_right _ hmgf
    _ = mgfRound * (q * (P ^ B * Q ^ B)) := by rw [Nat.mul_assoc]

/-! ### Signed wrap-noise decomposition & active coordinates -/

def isCompact : Encoding → Bool
  | .compact => true
  | _ => false

def thresh (s : Setup k w) : Nat :=
  match s.mode with
  | .compact => (s.q - 7) / 16
  | _ => (s.M - 1) - (s.M + 1) / 2

def activeCoords (s : Setup k w) : List (Fin 256) :=
  match s.mode with
  | .compact => (List.finRange 64).map fun h => ⟨4 * h.val, by omega⟩
  | .rom48 => (List.finRange 128).map fun h => ⟨h.val, by omega⟩
  | .direct => List.finRange 256

def c1Round (s : Setup k w) (c : Coins k w) : Vec k :=
  fun j l => roundErr s.q s.scale (dot (s.matrix j) c.r l + c.e j l)

def decompNoise (s : Setup k w) (r e u : Vec k) (fl : Int) (i : Nat) (z : Vec k) (h : Fin 256) : Int :=
  dot (err s.q (s.publicKey i) (mv (tr s.matrix) z)) r h - dot e z h - dot u z h + fl

private theorem dot_mod_split {k : Nat} (q : Nat) (a b c z : Vec k) (h : Fin 256)
    (heq : ∀ j l, a j l % (q : Int) = (b j l + c j l) % (q : Int)) :
    dot a z h % (q : Int) = (dot b z h + dot c z h) % (q : Int) := by
  have hsum : ∀ (m : Nat) (f g : Fin m → Int), (∀ i, f i % (q : Int) = g i % (q : Int)) →
      (List.ofFn f).sum % (q : Int) = (List.ofFn g).sum % (q : Int) := by
    intro m f g hfg
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.sum_cons, List.sum_cons,
        Int.add_emod, hfg 0, ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hfg i.succ),
        ← Int.add_emod]
  have hadd : ∀ (m : Nat) (f g : Fin m → Int),
      (List.ofFn fun i => f i + g i).sum = (List.ofFn f).sum + (List.ofFn g).sum := by
    intro m f g
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.sum_cons, List.sum_cons,
        List.sum_cons, ih (fun i => f i.succ) (fun i => g i.succ)]; omega
  unfold dot
  rw [← hadd]
  apply hsum
  intro j
  rw [← hadd]
  apply hsum
  intro i
  rw [← Int.add_mul, Int.mul_emod, heq j i, ← Int.mul_emod]

/-- The exact signed wrap noise (`decompNoise`) is congruent modulo `q` to `sender - project`,
yielding `margin = true` without the conservative `ℓ₁` `ShortCoins` triangle inequality. -/
theorem margin_of_decomp (s : Setup k w) (c : Coins k w) (i : Nat) (z : Vec k) (a : Row w)
    (ship : Shipped s)
    (small : ∀ h ∈ activeCoords s,
      (decompNoise s c.r c.e (c1Round s c) (c.flood i h) i z h).natAbs ≤ thresh s) :
    margin s c i z a = true := by
  let x := sender s c i
  let y := project s.q s.scale (c1 s c) z
  have hsmall : ∀ h ∈ activeCoords s, (center s.q (x h - y h)).natAbs ≤ thresh s := by
    intro h hh
    let ep := err s.q (s.publicKey i) (mv (tr s.matrix) z)
    let eu := err s.q (expandedFirst s c) (mv s.matrix c.r)
    let d := decompNoise s c.r c.e (c1Round s c) (c.flood i h) i z h
    have heu : ∀ j l, eu j l % (s.q : Int) = (c.e j l + c1Round s c j l) % (s.q : Int) := by
      intro j l
      have h1 : eu j l % (s.q : Int) = (expandedFirst s c j l - mv s.matrix c.r j l) % (s.q : Int) := by
        have := center_mod s.q (expandedFirst s c j l - mv s.matrix c.r j l) 0
        change center s.q (expandedFirst s c j l - mv s.matrix c.r j l) % (s.q : Int) =
          (expandedFirst s c j l - mv s.matrix c.r j l) % (s.q : Int)
        simpa only [Int.zero_add, Int.sub_zero] using this
      have h2 : c1Round s c j l % (s.q : Int) =
          (expandedFirst s c j l - (mv s.matrix c.r j l + c.e j l)) % (s.q : Int) := by
        have := center_mod s.q (expandedFirst s c j l - (dot (s.matrix j) c.r l + c.e j l)) 0
        change center s.q (expandedFirst s c j l - (dot (s.matrix j) c.r l + c.e j l)) % (s.q : Int) =
          (expandedFirst s c j l - (dot (s.matrix j) c.r l + c.e j l)) % (s.q : Int)
        simpa only [Int.zero_add, Int.sub_zero] using this
      rw [h1, Int.add_emod, h2, ← Int.add_emod]
      congr 1; omega
    have hdot_eu : dot eu z h % (s.q : Int) = (dot c.e z h + dot (c1Round s c) z h) % (s.q : Int) :=
      dot_mod_split s.q eu c.e (c1Round s c) z h heu
    have eq : (x h - y h) % (s.q : Int) = d % (s.q : Int) := by
      change (dot (s.publicKey i) c.r h + c.flood i h - dot (expandedFirst s c) z h) % _ = _
      rw [show dot (s.publicKey i) c.r h + c.flood i h - dot (expandedFirst s c) z h =
          (dot (s.publicKey i) c.r h - dot (expandedFirst s c) z h) + c.flood i h by omega,
        Int.add_emod, cancel s.q s.matrix c.r z _ _ h, ← Int.add_emod,
        Int.add_emod, Int.sub_emod (dot ep c.r h), hdot_eu, ← Int.sub_emod, ← Int.add_emod]
      congr 1; unfold d decompNoise ep; omega
    have hd : d.natAbs ≤ thresh s := small h hh
    have hm : d.natAbs ≤ s.M := by
      have qeq : s.q = 4 * s.M + 1 := rfl
      cases mode : s.mode <;> simp only [thresh, mode] at hd <;> omega
    rw [center_small eq (by unfold Setup.q; omega) (by unfold Setup.q; omega)]
    exact hd
  cases mode : s.mode <;> simp only [margin, mode]
  · simp only [bitMargin, List.all_eq_true]
    intro j _ h _
    have hw : w ≤ 16 := ship.2.2
    let idx : Fin 256 := ⟨16 * j.val + h.val, by omega⟩
    have hmem : idx ∈ activeCoords s := by simp [activeCoords, mode]
    have hd : (center (4 * s.M + 1) (x idx - y idx)).natAbs ≤ (s.M - 1) - (s.M + 1) / 2 := by
      have := hsmall idx hmem; simpa [thresh, mode, Setup.q] using this
    let v := x idx + encode s.M (bits (a j) h)
    let q := 4 * s.M + 1
    let ax := expand q 4 (compress q 4 v)
    let e := center q (ax - v)
    let d := center q (x idx - y idx)
    have he : e.natAbs ≤ (s.M + 1) / 2 := symbol_round ship.1 v
    have hsum : (ax - y idx - encode s.M (bits (a j) h)) % (q : Int) = (e + d) % (q : Int) := by
      have ce : ax % (q : Int) = (v + e) % (q : Int) := (center_mod q ax v).symm
      have cd : x idx % (q : Int) = (y idx + d) % (q : Int) := (center_mod q (x idx) (y idx)).symm
      rw [show ax - y idx - encode s.M (bits (a j) h) = ax - (y idx + encode s.M (bits (a j) h)) by omega,
        Int.sub_emod, ce, ← Int.sub_emod]
      rw [show v + e - (y idx + encode s.M (bits (a j) h)) = e + (x idx - y idx) by unfold v; omega,
        Int.add_emod, Int.sub_emod (x idx), cd, ← Int.sub_emod (y idx + d),
        show y idx + d - y idx = d by omega, ← Int.add_emod]
    have hlarge := s.large
    have hd' : d.natAbs ≤ (s.M - 1) - (s.M + 1) / 2 := hd
    change close s.M (center q (ax - y idx - encode s.M (bits (a j) h))) = true
    rw [center_small hsum (by unfold q; omega) (by unfold q; omega)]
    exact decide_eq_true (by omega)
  · simp only [bitMargin, List.all_eq_true]
    intro j _ h _
    let idx : Fin 256 := ⟨16 * j.val + h.val, by omega⟩
    have hmem : idx ∈ activeCoords s := by
      simp only [activeCoords, mode, List.mem_map, List.mem_finRange, true_and]
      exact ⟨⟨16 * j.val + h.val, by omega⟩, rfl⟩
    have hd : (center (4 * s.M + 1) (x idx - y idx)).natAbs ≤ (s.M - 1) - (s.M + 1) / 2 := by
      have := hsmall idx hmem; simpa [thresh, mode, Setup.q] using this
    let v := x idx + encode s.M (c.seed i j h)
    let q := 4 * s.M + 1
    let ax := expand q 4 (compress q 4 v)
    let e := center q (ax - v)
    let d := center q (x idx - y idx)
    have he : e.natAbs ≤ (s.M + 1) / 2 := symbol_round ship.1 v
    have hsum : (ax - y idx - encode s.M (c.seed i j h)) % (q : Int) = (e + d) % (q : Int) := by
      have ce : ax % (q : Int) = (v + e) % (q : Int) := (center_mod q ax v).symm
      have cd : x idx % (q : Int) = (y idx + d) % (q : Int) := (center_mod q (x idx) (y idx)).symm
      rw [show ax - y idx - encode s.M (c.seed i j h) = ax - (y idx + encode s.M (c.seed i j h)) by omega,
        Int.sub_emod, ce, ← Int.sub_emod]
      rw [show v + e - (y idx + encode s.M (c.seed i j h)) = e + (x idx - y idx) by unfold v; omega,
        Int.add_emod, Int.sub_emod (x idx), cd, ← Int.sub_emod (y idx + d),
        show y idx + d - y idx = d by omega, ← Int.add_emod]
    have hlarge := s.large
    have hd' : d.natAbs ≤ (s.M - 1) - (s.M + 1) / 2 := hd
    change close s.M (center q (ax - y idx - encode s.M (c.seed i j h))) = true
    rw [center_small hsum (by unfold q; omega) (by unfold q; omega)]
    exact decide_eq_true (by omega)
  · simp only [compactMargin, List.all_eq_true]
    intro h _
    let idx : Fin 256 := ⟨4 * h.val, by omega⟩
    have hmem : idx ∈ activeCoords s := by
      simp only [activeCoords, mode, List.mem_map, List.mem_finRange, true_and]
      exact ⟨h, rfl⟩
    let d := center s.q (x idx - y idx)
    have hd : d.natAbs ≤ (s.q - 7) / 16 := by
      have := hsmall idx hmem; simpa [thresh, mode] using this
    have hq : 17 ≤ s.q := by have := s.large; unfold Setup.q; omega
    have eq : (y idx - x idx) % (s.q : Int) = (-d) % (s.q : Int) := by
      have ha : x idx % (s.q : Int) = (y idx + d) % (s.q : Int) := (center_mod s.q _ _).symm
      rw [Int.sub_emod, ha, ← Int.sub_emod]
      congr 1; omega
    apply decide_eq_true
    change -((s.q : Int) - 7) ≤ 16 * center s.q (y idx - x idx) ∧
      16 * center s.q (y idx - x idx) ≤ (s.q : Int) - 7
    rw [center_small eq (by omega) (by omega)]
    omega

/-! ### Connecting `dot` on `Vec k` to `Tail.linComb (k * 256)` -/

def vecOfList (k : Nat) (xs : List Int) : Vec k :=
  fun j l => xs.getD (j.val * 256 + l.val) 0

def dotCoeff {k : Nat} (a : Vec k) (h : Fin 256) (m : Fin (k * 256)) : Int :=
  let j : Fin k := ⟨m.val / 256, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m.isLt (Nat.mul_comm k 256))⟩
  let i : Fin 256 := ⟨m.val % 256, Nat.mod_lt _ (by decide)⟩
  if i.val ≤ h.val then a j ⟨(h.val - i.val) % 256, by omega⟩
  else -a j ⟨(256 + h.val - i.val) % 256, by omega⟩

theorem dotCoeff_natAbs_le {k C : Nat} {a : Vec k} (ha : ∀ j l, (a j l).natAbs ≤ C)
    (h : Fin 256) (m : Fin (k * 256)) : (dotCoeff a h m).natAbs ≤ C := by
  dsimp only [dotCoeff]
  split
  · exact ha _ _
  · rw [Int.natAbs_neg]; exact ha _ _

theorem dot_vecOfList_eq_linComb {k : Nat} (xs : List Int) (a : Vec k) (h : Fin 256) :
    dot (vecOfList k xs) a h = linComb (k * 256) (dotCoeff a h) xs := by
  unfold dot vecOfList linComb
  rw [← sum_ofFn_mul k 256 (fun m => dotCoeff a h m * xs.getD m.val 0)]
  apply congrArg List.sum; apply List.ext_getElem
  · rw [List.length_ofFn, List.length_ofFn]
  · intro j hj hj'
    rw [List.length_ofFn] at hj
    simp only [List.getElem_ofFn]
    apply congrArg List.sum; apply List.ext_getElem
    · rw [List.length_ofFn, List.length_ofFn]
    · intro i hi hi'
      rw [List.length_ofFn] at hi
      simp only [List.getElem_ofFn, dotCoeff]
      have hdiv : (j * 256 + i) / 256 = j := by omega
      have hmod : (j * 256 + i) % 256 = i := by omega
      simp only [hdiv, hmod, Int.mul_comm]

theorem dot_left_vecOfList_eq_linComb {k : Nat} (a : Vec k) (xs : List Int) (h : Fin 256) :
    dot a (vecOfList k xs) h = linComb (k * 256) (dotCoeff a h) xs := by
  rw [commute, dot_vecOfList_eq_linComb]

/-! ### Joint `n`-seat block draw space and failure probability bounds for all 12 shipped configs -/

abbrev BlockDraw := ((List Int × List Int) × List Int) × List (List Int)

def blockDrawSpace (k q scale n : Nat) (Dr Df : List Int) : List BlockDraw :=
  let uDist := (List.range q).map fun x : Nat => roundErr q scale (x : Int)
  pairSpace
    (pairSpace (pairSpace (seqs Dr (k * 256)) (seqs Dr (k * 256))) (seqs uDist (k * 256)))
    (seqs (seqs Df 256) n)

def blockDrawNoise (s : Setup k w) (keys : Nat → Vec k) (i : Nat) (h : Fin 256) (ω : BlockDraw) : Int :=
  decompNoise s (vecOfList k ω.1.1.1) (vecOfList k ω.1.1.2) (vecOfList k ω.1.2)
    ((ω.2.getD i []).getD h.val 0) i (keys i) h

/-- Every seat `i < n` and every active wrap coordinate stays within `thresh s`. -/
def blockDrawGood (s : Setup k w) (n : Nat) (keys : Nat → Vec k) (ω : BlockDraw) : Bool :=
  (List.range n).all fun i =>
    (activeCoords s).all fun h => decide ((blockDrawNoise s keys i h ω).natAbs ≤ thresh s)

/-- On any good draw (matching `c₁` rounding `u`), every seat satisfies `margin = true`. -/
theorem blockDrawGood_implies_margin (s : Setup k w) (n : Nat) (keys : Nat → Vec k)
    (c : Coins k w) (ω : BlockDraw) (ship : Shipped s)
    (hgood : blockDrawGood s n keys ω = true)
    (hr : c.r = vecOfList k ω.1.1.1) (he : c.e = vecOfList k ω.1.1.2)
    (hu : c1Round s c = vecOfList k ω.1.2)
    (hfl : ∀ i < n, ∀ h ∈ activeCoords s, c.flood i h = (ω.2.getD i []).getD h.val 0)
    {i : Nat} (hi : i < n) (a : Row w) :
    margin s c i (keys i) a = true := by
  apply margin_of_decomp s c i (keys i) a ship
  intro h hh
  simp only [blockDrawGood, List.all_eq_true] at hgood
  have hih := of_decide_eq_true (hgood i (List.mem_range.mpr hi) h hh)
  unfold blockDrawNoise at hih
  rwa [hr, he, hu, hfl i hi h hh]

/-- Fixed-point certificate verifier for any shipped `(M, k, du, compact)` slot-wrap parameter set. -/
def slotCertOk (M k du : Nat) (compact : Bool) (D mgfRHi mgfFHi bits : Nat) : Bool :=
  let q := 4 * M + 1
  let c1Du := du + if compact then 1 else 0
  let scale := 2 ^ c1Du
  let rmax := (2 * M + scale / 2) / scale
  let w := ceilDiv rmax 32
  let thr := if compact then (q - 7) / 16 else (M - 1) - (M + 1) / 2
  let P := D + 1
  let Q := D
  let rHi := ceilDiv (P * S64) Q
  let rLo := (P * S64) / Q
  let invHi := ceilDiv (Q * S64) P
  let riemSum := S64 + ((List.range 32).map fun j =>
    w * (fpPowHi S64 rHi 18 (4 * (j + 1) * w) + fpPowHi S64 invHi 18 (4 * (j + 1) * w))).sum
  let mgfRound := ceilDiv (scale * riemSum) q
  let perUnit := mulHi S64 (mulHi S64 mgfRHi mgfRHi) mgfRound
  let mgfTot := mulHi S64 (fpPowHi S64 perUnit 11 (k * 256)) mgfFHi
  let thrLo := fpPowLo S64 rLo 25 (thr + 1)
  decide (2 * 2 ^ bits * mgfTot ≤ thrLo)

/-- Single-coordinate failure bound on the full joint `n`-seat `BlockDraw` space. -/
theorem slot_coord_failure_of_cert (s : Setup k w) (n : Nat) (keys : Nat → Vec k)
    (Dr Df : List Int) (Br Bf D mgfRHi mgfFHi bits : Nat)
    (ship : Shipped s) (hD : 0 < D)
    (hDr_sym : Symm Dr) (hDr_bd : ∀ x ∈ Dr, x.natAbs ≤ Br)
    (hDr_mgf : MgfBound (D + 1) D (4 * Br) Dr (fun x => (4 : Int) * x) mgfRHi S64)
    (hDf_sym : Symm Df) (hDf_bd : ∀ x ∈ Df, x.natAbs ≤ Bf)
    (hDf_mgf : MgfBound (D + 1) D Bf Df (fun x => x) mgfFHi S64)
    (hcert : slotCertOk s.M k s.du (isCompact s.mode) D mgfRHi mgfFHi bits = true)
    {i : Nat} (hi : i < n) (hauth : authentic s i (keys i) = true) (h : Fin 256) :
    (blockDrawSpace k s.q s.scale n Dr Df).countP
      (fun ω => decide (thresh s + 1 ≤ (blockDrawNoise s keys i h ω).natAbs)) * 2 ^ bits ≤
      (blockDrawSpace k s.q s.scale n Dr Df).length := by
  have hS : 0 < S64 := by decide
  have hQP : D ≤ D + 1 := Nat.le_succ D
  have hqpos : 0 < s.q := by unfold Setup.q; omega
  have hscale_eq : s.scale = 2 ^ (s.du + if isCompact s.mode then 1 else 0) := by
    unfold Setup.scale isCompact; cases s.mode <;> rfl
  have hscale_ge2 : 2 ≤ s.scale := by
    rw [hscale_eq]
    have hdu : 12 ≤ s.du := by rcases ship.2.1 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
    exact Nat.le_trans (by decide : 2 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by decide) (by omega))
  have hscale_even : s.scale % 2 = 0 := by
    rw [hscale_eq]
    have hdu : 1 ≤ s.du + if isCompact s.mode then 1 else 0 := by
      rcases ship.2.1 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
    obtain ⟨m, hm⟩ : ∃ m, s.du + (if isCompact s.mode then 1 else 0) = m + 1 :=
      ⟨s.du + (if isCompact s.mode then 1 else 0) - 1, by omega⟩
    rw [hm, Nat.pow_succ]; omega
  have h2scale_le : 2 * s.scale ≤ 4 * s.M + 1 := by
    rw [hscale_eq]
    rcases ship.1 with hM | hM | hM <;> rcases ship.2.1 with ⟨_, hdu⟩ | ⟨_, hdu⟩ <;>
      cases hm : s.mode <;> simp [hM, hdu, isCompact]
  let rmax := (2 * s.M + s.scale / 2) / s.scale
  let bw := ceilDiv rmax 32
  have hRw : rmax ≤ 32 * bw := by rw [Nat.mul_comm]; exact ceilDiv_sound (by decide) rmax
  have hf18 : 4 * (32 * bw) < 2 ^ 18 := by
    have : bw ≤ 512 := by
      unfold bw rmax; rw [hscale_eq]
      rcases ship.1 with hM | hM | hM <;> rcases ship.2.1 with ⟨_, hdu⟩ | ⟨_, hdu⟩ <;>
        cases s.mode <;> simp [hM, hdu, ceilDiv, isCompact]
    omega
  have hk256 : k * 256 < 2 ^ 11 := by
    rcases ship.2.1 with ⟨hk, _⟩ | ⟨hk, _⟩ <;> omega
  have hthr_eq : thresh s = if isCompact s.mode then (s.q - 7) / 16 else (s.M - 1) - (s.M + 1) / 2 := by
    unfold thresh isCompact; cases s.mode <;> rfl
  have hthr25 : thresh s + 1 < 2 ^ 25 := by
    rw [hthr_eq]; unfold Setup.q
    rcases ship.1 with hM | hM | hM <;> cases s.mode <;> simp [hM, isCompact]
  have hkeys : ∀ j l, (keys i j l).natAbs ≤ 4 ∧
      (err s.q (s.publicKey i) (mv (tr s.matrix) (keys i)) j l).natAbs ≤ 4 := by
    intro j l
    simp only [authentic, List.all_eq_true] at hauth
    have hk := of_decide_eq_true (hauth j (List.mem_finRange _) l (List.mem_finRange _))
    change (keys i j l).natAbs ≤ 4 ∧ (center s.q (s.publicKey i j l - dot (fun b => s.matrix b j) (keys i) l)).natAbs ≤ 4
    omega
  -- Reduce to the 4-factor marginal space `(rL, eL, uL, fl0)` (projecting out all other `(i', h') ≠ (i, h)` of flood!)
  let uDist := (List.range s.q).map fun x : Nat => roundErr s.q s.scale (x : Int)
  let base3 := pairSpace (pairSpace (seqs Dr (k * 256)) (seqs Dr (k * 256))) (seqs uDist (k * 256))
  let marg4 := pairSpace base3 Df
  let ep := err s.q (s.publicKey i) (mv (tr s.matrix) (keys i))
  let f3 (b : (List Int × List Int) × List Int) : Int :=
    linComb (k * 256) (dotCoeff ep h) b.1.1 +
    linComb (k * 256) (fun m => -dotCoeff (keys i) h m) b.1.2 +
    linComb (k * 256) (fun m => -dotCoeff (keys i) h m) b.2
  let f4 (p : ((List Int × List Int) × List Int) × Int) : Int := f3 p.1 + p.2
  have hnoise_eq : ∀ ω : BlockDraw, blockDrawNoise s keys i h ω = f3 ω.1 + (ω.2.getD i []).getD h.val 0 := by
    intro ω
    unfold blockDrawNoise decompNoise f3 ep
    rw [dot_left_vecOfList_eq_linComb, dot_vecOfList_eq_linComb, dot_vecOfList_eq_linComb,
      ← linComb_neg, ← linComb_neg]
    omega
  -- Step 1: Marginal projection from `seqs (seqs Df 256) n` down to `Df`
  have hsp : blockDrawSpace k s.q s.scale n Dr Df = pairSpace base3 (seqs (seqs Df 256) n) := rfl
  have hproj :
      (blockDrawSpace k s.q s.scale n Dr Df).countP
        (fun ω => decide (thresh s + 1 ≤ (blockDrawNoise s keys i h ω).natAbs)) * Df.length =
      marg4.countP (fun p => decide (thresh s + 1 ≤ (f4 p).natAbs)) * (seqs (seqs Df 256) n).length := by
    rw [hsp]
    unfold marg4
    simp only [countP_eq_sumOver, pairSpace, sumOver_flatMap, sumOver_map]
    rw [← sumOver_mul_right, ← sumOver_mul_right]
    apply sumOver_congr
    intro b _
    have hfl1 := countP_seqs_coord (seqs Df 256)
      (fun row => decide (thresh s + 1 ≤ (f3 b + row.getD h.val 0).natAbs)) [] hi
    have hfl2 := countP_seqs_coord Df
      (fun x => decide (thresh s + 1 ≤ (f3 b + x).natAbs)) 0 h.isLt
    simp only [countP_eq_sumOver] at hfl1 hfl2
    have hstep : sumOver (seqs (seqs Df 256) n)
        (fun fl => if decide (thresh s + 1 ≤ (blockDrawNoise s keys i h (b, fl)).natAbs) then 1 else 0) =
        sumOver (seqs (seqs Df 256) n)
        (fun fl => if decide (thresh s + 1 ≤ (f3 b + (fl.getD i []).getD h.val 0).natAbs) then 1 else 0) :=
      sumOver_congr fun fl _ => by rw [hnoise_eq (b, fl)]
    rw [hstep]
    by_cases hDf0 : Df.length = 0
    · have hnil : Df = [] := List.eq_nil_of_length_eq_zero hDf0
      subst hnil
      simp only [List.length_nil, Nat.mul_zero, sumOver_nil]
      have h0 : (seqs ([] : List Int) 256).length = 0 := by rw [length_seqs]; simp
      have hnil2 : seqs ([] : List Int) 256 = [] := List.eq_nil_of_length_eq_zero h0
      rw [hnil2]
      have h0' : (seqs ([] : List (List Int)) n).length = 0 := by
        rw [length_seqs]; cases n with | zero => omega | succ _ => simp
      rw [h0', Nat.zero_mul]
    · have hposDf : 0 < Df.length := Nat.pos_of_ne_zero hDf0
      have hposRow : 0 < (seqs Df 256).length := by rw [length_seqs]; exact Nat.pow_pos hposDf
      apply Nat.eq_of_mul_eq_mul_right hposRow
      calc sumOver (seqs (seqs Df 256) n)
            (fun fl => if decide (thresh s + 1 ≤ (f3 b + (fl.getD i []).getD h.val 0).natAbs) then 1 else 0) *
            Df.length * (seqs Df 256).length
          = (sumOver (seqs (seqs Df 256) n)
              (fun fl => if decide (thresh s + 1 ≤ (f3 b + (fl.getD i []).getD h.val 0).natAbs) then 1 else 0) *
              (seqs Df 256).length) * Df.length := by ac_rfl
        _ = (sumOver (seqs Df 256)
              (fun row => if decide (thresh s + 1 ≤ (f3 b + row.getD h.val 0).natAbs) then 1 else 0) *
              (seqs (seqs Df 256) n).length) * Df.length := by rw [hfl1]
        _ = (sumOver (seqs Df 256)
              (fun row => if decide (thresh s + 1 ≤ (f3 b + row.getD h.val 0).natAbs) then 1 else 0) *
              Df.length) * (seqs (seqs Df 256) n).length := by ac_rfl
        _ = (sumOver Df (fun x => if decide (thresh s + 1 ≤ (f3 b + x).natAbs) then 1 else 0) *
              (seqs Df 256).length) * (seqs (seqs Df 256) n).length := by rw [hfl2]
        _ = sumOver Df (fun x => if decide (thresh s + 1 ≤ (f4 (b, x)).natAbs) then 1 else 0) *
              (seqs (seqs Df 256) n).length * (seqs Df 256).length := by
            change (sumOver Df (fun x => if decide (thresh s + 1 ≤ (f4 (b, x)).natAbs) then 1 else 0) *
              (seqs Df 256).length) * (seqs (seqs Df 256) n).length = _
            rw [Nat.mul_assoc, Nat.mul_comm (seqs Df 256).length, ← Nat.mul_assoc]
  -- Step 2: Check `Df.length = 0` degenerate case cleanly
  by_cases hDf0 : Df.length = 0
  · have hnil : Df = [] := List.eq_nil_of_length_eq_zero hDf0
    subst hnil
    have h0 : (seqs ([] : List Int) 256).length = 0 := by rw [length_seqs]; simp
    have hnil2 : seqs ([] : List Int) 256 = [] := List.eq_nil_of_length_eq_zero h0
    have h0' : (seqs ([] : List (List Int)) n).length = 0 := by
      rw [length_seqs]; cases n with | zero => omega | succ _ => simp
    have hnil3 : seqs (seqs ([] : List Int) 256) n = [] := by
      rw [hnil2]; exact List.eq_nil_of_length_eq_zero h0'
    have hlen0 : (blockDrawSpace k s.q s.scale n Dr []).length = 0 := by
      unfold blockDrawSpace; rw [length_pairSpace, hnil3, List.length_nil, Nat.mul_zero]
    have hnil4 : blockDrawSpace k s.q s.scale n Dr [] = [] := List.eq_nil_of_length_eq_zero hlen0
    rw [hnil4]; simp
  -- Step 3: Build the 4-factor MGF bound on `marg4` (both `+f4` and `-f4`)!
  have hposDf : 0 < Df.length := Nat.pos_of_ne_zero hDf0
  let rHi := ceilDiv ((D + 1) * S64) D
  let invHi := ceilDiv (D * S64) (D + 1)
  let riemSum := S64 + ((List.range 32).map fun j =>
    bw * (fpPowHi S64 rHi 18 (4 * (j + 1) * bw) + fpPowHi S64 invHi 18 (4 * (j + 1) * bw))).sum
  let mgfRound := ceilDiv (s.scale * riemSum) s.q
  let perUnit := mulHi S64 (mulHi S64 mgfRHi mgfRHi) mgfRound
  let mgfTot := mulHi S64 (fpPowHi S64 perUnit 11 (k * 256)) mgfFHi
  have hmgf_r_any : ∀ c : Fin (k * 256) → Int, (∀ m, (c m).natAbs ≤ 4) →
      MgfBound (D + 1) D ((k * 256) * (4 * Br)) (seqs Dr (k * 256)) (linComb (k * 256) c)
        (mgfRHi ^ (k * 256)) (S64 ^ (k * 256)) := by
    intro c hc
    refine MgfBound.linComb_of_each (fun m x hx => by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hc m) (hDr_bd x hx)) fun m => ?_
    unfold MgfBound at hDr_mgf ⊢
    exact Nat.le_trans
      (Nat.mul_le_mul_right S64 (hDr_sym.scale_le hQP hDr_bd (hc m) (Nat.le_refl _))) hDr_mgf
  have hround_bd : ∀ x : Nat, x < s.q → (roundErr s.q s.scale (x : Int)).natAbs ≤ rmax :=
    fun x _ => c1_round_bound s.large hscale_ge2 hscale_even h2scale_le (x : Int)
  have hu_bd : ∀ u ∈ uDist, u.natAbs ≤ 32 * bw := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    exact Nat.le_trans (hround_bd x (List.mem_range.mp hx)) hRw
  have hmgf_u_any : ∀ c : Fin (k * 256) → Int, (∀ m, (c m).natAbs ≤ 4) →
      MgfBound (D + 1) D ((k * 256) * (4 * (32 * bw))) (seqs uDist (k * 256)) (linComb (k * 256) c)
        (mgfRound ^ (k * 256)) (S64 ^ (k * 256)) := by
    intro c hc
    refine MgfBound.linComb_of_each (fun m u hu => by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hc m) (hu_bd u hu)) fun m =>
      roundErr_mgf_of_fp hD hQP hS hqpos (by omega) hRw hf18 hround_bd (hc m)
  have hB12 : ∀ b ∈ base3, (f3 b).natAbs ≤
      (k * 256) * (4 * Br) + (k * 256) * (4 * Br) + (k * 256) * (4 * (32 * bw)) := by
    intro b hb
    have hpair := mem_pairSpace.mp hb
    have h12 := mem_pairSpace.mp hpair.1
    have hrb := h12.1
    have heb := h12.2
    have hub := hpair.2
    have h1 := linComb_natAbs_le (k * 256) (4 * Br) (dotCoeff ep h) b.1.1 fun m => by
      obtain ⟨hl, hm⟩ := mem_seqs hrb
      have hm' : m.val < b.1.1.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some]
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (dotCoeff_natAbs_le (fun j l => (hkeys j l).2) h m)
        (hDr_bd _ (hm _ (List.getElem_mem hm')))
    have h2 := linComb_natAbs_le (k * 256) (4 * Br) (fun m => -dotCoeff (keys i) h m) b.1.2 fun m => by
      obtain ⟨hl, hm⟩ := mem_seqs heb
      have hm' : m.val < b.1.2.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some]
      rw [Int.natAbs_mul, Int.natAbs_neg]
      exact Nat.mul_le_mul (dotCoeff_natAbs_le (fun j l => (hkeys j l).1) h m)
        (hDr_bd _ (hm _ (List.getElem_mem hm')))
    have h3 := linComb_natAbs_le (k * 256) (4 * (32 * bw)) (fun m => -dotCoeff (keys i) h m) b.2 fun m => by
      obtain ⟨hl, hm⟩ := mem_seqs hub
      have hm' : m.val < b.2.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some]
      rw [Int.natAbs_mul, Int.natAbs_neg]
      exact Nat.mul_le_mul (dotCoeff_natAbs_le (fun j l => (hkeys j l).1) h m)
        (hu_bd _ (hm _ (List.getElem_mem hm')))
    unfold f3; omega
  have hbuild_mgf : ∀ (sgn : Bool),
      MgfBound (D + 1) D
        (((k * 256) * (4 * Br) + (k * 256) * (4 * Br) + (k * 256) * (4 * (32 * bw))) + Bf)
        marg4 (fun p => if sgn then f4 p else -f4 p) mgfTot S64 := by
    intro sgn
    let c1 : Fin (k * 256) → Int := fun m => if sgn then dotCoeff ep h m else -dotCoeff ep h m
    let c2 : Fin (k * 256) → Int := fun m => if sgn then -dotCoeff (keys i) h m else dotCoeff (keys i) h m
    have hc1 : ∀ m, (c1 m).natAbs ≤ 4 := fun m => by
      cases sgn <;> simp only [c1, ↓reduceIte, Bool.false_eq_true, Int.natAbs_neg] <;>
        exact dotCoeff_natAbs_le (fun j l => (hkeys j l).2) h m
    have hc2 : ∀ m, (c2 m).natAbs ≤ 4 := fun m => by
      cases sgn <;> simp only [c2, ↓reduceIte, Bool.false_eq_true, Int.natAbs_neg] <;>
        exact dotCoeff_natAbs_le (fun j l => (hkeys j l).1) h m
    have hm1 := hmgf_r_any c1 hc1
    have hm2 := hmgf_r_any c2 hc2
    have hm3 := hmgf_u_any c2 hc2
    have h12 := hm1.add
      (fun xs hxs => linComb_natAbs_le _ _ c1 xs fun m => by
        obtain ⟨hl, hm⟩ := mem_seqs hxs; have hm' : m.val < xs.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some]
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hc1 m) (hDr_bd _ (hm _ (List.getElem_mem hm'))))
      (fun xs hxs => linComb_natAbs_le _ _ c2 xs fun m => by
        obtain ⟨hl, hm⟩ := mem_seqs hxs; have hm' : m.val < xs.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some]
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hc2 m) (hDr_bd _ (hm _ (List.getElem_mem hm'))))
      hm2
    have h123 := h12.add
      (fun p hp => by
        have h1 := linComb_natAbs_le _ _ c1 p.1 fun m => by
          obtain ⟨hl, hm⟩ := mem_seqs (mem_pairSpace.mp hp).1; have hm' : m.val < p.1.length := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some]
          rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hc1 m) (hDr_bd _ (hm _ (List.getElem_mem hm')))
        have h2 := linComb_natAbs_le _ _ c2 p.2 fun m => by
          obtain ⟨hl, hm⟩ := mem_seqs (mem_pairSpace.mp hp).2; have hm' : m.val < p.2.length := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some]
          rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hc2 m) (hDr_bd _ (hm _ (List.getElem_mem hm')))
        omega)
      (fun xs hxs => linComb_natAbs_le _ _ c2 xs fun m => by
        obtain ⟨hl, hm⟩ := mem_seqs hxs; have hm' : m.val < xs.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some]
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hc2 m) (hu_bd _ (hm _ (List.getElem_mem hm'))))
      hm3
    have hDf_s : MgfBound (D + 1) D Bf Df (fun x => if sgn then x else -x) mgfFHi S64 := by
      cases sgn
      · unfold MgfBound at hDf_mgf ⊢
        simpa only [Bool.false_eq_true, ↓reduceIte, ← hDf_sym (fun x => expW (D + 1) D Bf x)] using hDf_mgf
      · exact hDf_mgf
    have h1234 := h123.add
      (fun b hb => by
        have hbd := hB12 b hb
        cases sgn
        · have heq : (linComb (k * 256) c1 b.1.1 + linComb (k * 256) c2 b.1.2) + linComb (k * 256) c2 b.2 = -f3 b := by
            unfold f3 c1 c2
            simp only [Bool.false_eq_true, ↓reduceIte]
            have e1 : linComb (k * 256) (fun m => -dotCoeff ep h m) b.1.1 = -linComb (k * 256) (dotCoeff ep h) b.1.1 :=
              (linComb_neg (k * 256) (dotCoeff ep h) b.1.1).symm
            have e2 : linComb (k * 256) (fun m => -dotCoeff (keys i) h m) b.1.2 = -linComb (k * 256) (dotCoeff (keys i) h) b.1.2 :=
              (linComb_neg (k * 256) (dotCoeff (keys i) h) b.1.2).symm
            have e3 : linComb (k * 256) (fun m => -dotCoeff (keys i) h m) b.2 = -linComb (k * 256) (dotCoeff (keys i) h) b.2 :=
              (linComb_neg (k * 256) (dotCoeff (keys i) h) b.2).symm
            change (linComb (k * 256) (fun m => -dotCoeff ep h m) b.1.1 +
              linComb (k * 256) (dotCoeff (keys i) h) b.1.2) +
              linComb (k * 256) (dotCoeff (keys i) h) b.2 = _
            rw [e1, e2, e3]; omega
          rw [heq, Int.natAbs_neg]; exact hbd
        · exact hbd)
      (fun x hx => by
        cases sgn
        · simpa [Int.natAbs_neg] using hDf_bd x hx
        · exact hDf_bd x hx)
      hDf_s
    -- Compress `(mgfRHi^(k*256) * mgfRHi^(k*256) * mgfRound^(k*256)) * mgfFHi / S64^(3*k*256 + 1) ≤ mgfTot / S64`!
    have hstep1 : (mgfRHi * mgfRHi) * S64 ≤ mulHi S64 mgfRHi mgfRHi * (S64 * S64) :=
      mulHi_rat hS (Nat.le_refl _) (Nat.le_refl _)
    have hstep2 : (mgfRHi * mgfRHi * mgfRound) * S64 ≤ perUnit * (S64 * S64 * S64) :=
      mulHi_rat hS hstep1 (Nat.le_refl _)
    have hpow := fpPowHi_sound hS hstep2 11 (k * 256) hk256
    have htot := mulHi_rat hS hpow (Nat.le_refl (mgfFHi * S64))
    have hrat :
        (mgfRHi ^ (k * 256) * mgfRHi ^ (k * 256) * mgfRound ^ (k * 256) * mgfFHi) * S64 ≤
        mgfTot * (S64 ^ (k * 256) * S64 ^ (k * 256) * S64 ^ (k * 256) * S64) := by
      have hl : (mgfRHi * mgfRHi * mgfRound) ^ (k * 256) =
          mgfRHi ^ (k * 256) * mgfRHi ^ (k * 256) * mgfRound ^ (k * 256) := by
        rw [Nat.mul_pow, Nat.mul_pow]
      have hr : (S64 * S64 * S64) ^ (k * 256) =
          S64 ^ (k * 256) * S64 ^ (k * 256) * S64 ^ (k * 256) := by
        rw [Nat.mul_pow, Nat.mul_pow]
      rwa [hl, hr] at htot
    have hcomp := h1234.of_rat (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hS) (Nat.pow_pos hS)) (Nat.pow_pos hS)) hS) hrat
    unfold MgfBound at hcomp ⊢
    refine (sumOver_congr fun p _ => ?_) ▸ hcomp
    congr 1
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte, f4, f3, c1, c2]
      have e1 : linComb (k * 256) (fun m => -dotCoeff ep h m) p.1.1.1 = -linComb (k * 256) (dotCoeff ep h) p.1.1.1 :=
        (linComb_neg (k * 256) (dotCoeff ep h) p.1.1.1).symm
      have e2 : linComb (k * 256) (fun m => -dotCoeff (keys i) h m) p.1.1.2 = -linComb (k * 256) (dotCoeff (keys i) h) p.1.1.2 :=
        (linComb_neg (k * 256) (dotCoeff (keys i) h) p.1.1.2).symm
      have e3 : linComb (k * 256) (fun m => -dotCoeff (keys i) h m) p.1.2 = -linComb (k * 256) (dotCoeff (keys i) h) p.1.2 :=
        (linComb_neg (k * 256) (dotCoeff (keys i) h) p.1.2).symm
      change linComb (k * 256) (fun m => -dotCoeff ep h m) p.1.1.1 +
        linComb (k * 256) (dotCoeff (keys i) h) p.1.1.2 +
        linComb (k * 256) (dotCoeff (keys i) h) p.1.2 + -p.2 = _
      rw [e1, e2, e3]; omega
    · simp only [↓reduceIte, f4, f3, c1, c2]
  -- Step 4: Apply `MgfBound.tail_of_fp` on `marg4` (note if `thresh s + 1 > B_tot`, count is trivially 0!)
  let Btot := ((k * 256) * (4 * Br) + (k * 256) * (4 * Br) + (k * 256) * (4 * (32 * bw))) + Bf
  have hmarg_bd : ∀ p ∈ marg4, (f4 p).natAbs ≤ Btot := by
    intro p hp
    have h1 := hB12 p.1 (mem_pairSpace.mp hp).1
    have h2 := hDf_bd p.2 (mem_pairSpace.mp hp).2
    unfold f4; omega
  have hmarg_tail : marg4.countP (fun p => decide (thresh s + 1 ≤ (f4 p).natAbs)) * 2 ^ bits ≤ marg4.length := by
    by_cases hτB : thresh s + 1 ≤ Btot
    · have hcert' : 2 * 2 ^ bits * mgfTot ≤ fpPowLo S64 (((D + 1) * S64) / D) 25 (thresh s + 1) := by
        unfold slotCertOk at hcert
        have hco := of_decide_eq_true hcert
        change 2 * 2 ^ bits * mgfTot ≤ fpPowLo S64 (((D + 1) * S64) / D) 25 (thresh s + 1)
        have heq1 : mgfTot = mulHi S64 (fpPowHi S64 (mulHi S64 (mulHi S64 mgfRHi mgfRHi)
            (ceilDiv ((2 ^ (s.du + if isCompact s.mode then 1 else 0)) *
              (S64 + ((List.range 32).map fun j =>
                ceilDiv ((2 * s.M + (2 ^ (s.du + if isCompact s.mode then 1 else 0)) / 2) /
                  (2 ^ (s.du + if isCompact s.mode then 1 else 0))) 32 *
                (fpPowHi S64 (ceilDiv ((D + 1) * S64) D) 18 (4 * (j + 1) *
                  ceilDiv ((2 * s.M + (2 ^ (s.du + if isCompact s.mode then 1 else 0)) / 2) /
                    (2 ^ (s.du + if isCompact s.mode then 1 else 0))) 32) +
                 fpPowHi S64 (ceilDiv (D * S64) (D + 1)) 18 (4 * (j + 1) *
                  ceilDiv ((2 * s.M + (2 ^ (s.du + if isCompact s.mode then 1 else 0)) / 2) /
                    (2 ^ (s.du + if isCompact s.mode then 1 else 0))) 32))).sum))
              (4 * s.M + 1))) 11 (k * 256)) mgfFHi := by
          unfold mgfTot perUnit mgfRound riemSum bw rmax rHi invHi Setup.q
          rw [hscale_eq]
        rw [heq1, hthr_eq]
        exact hco
      exact MgfBound.tail_of_fp hD hQP hS hτB hthr25 hmarg_bd
        (by simpa using hbuild_mgf true) (by simpa using hbuild_mgf false) hcert'
    · have hzero : marg4.countP (fun p => decide (thresh s + 1 ≤ (f4 p).natAbs)) = 0 := by
        rw [List.countP_eq_zero]
        intro p hp
        have := hmarg_bd p hp
        simp only [decide_eq_true_eq]; omega
      rw [hzero, Nat.zero_mul]; exact Nat.zero_le _
  -- Lift back to `blockDrawSpace` via `hproj`!
  apply Nat.le_of_mul_le_mul_right _ hposDf
  calc (blockDrawSpace k s.q s.scale n Dr Df).countP
        (fun ω => decide (thresh s + 1 ≤ (blockDrawNoise s keys i h ω).natAbs)) * 2 ^ bits * Df.length
      = (blockDrawSpace k s.q s.scale n Dr Df).countP
          (fun ω => decide (thresh s + 1 ≤ (blockDrawNoise s keys i h ω).natAbs)) * Df.length * 2 ^ bits := by ac_rfl
    _ = marg4.countP (fun p => decide (thresh s + 1 ≤ (f4 p).natAbs)) * 2 ^ bits * (seqs (seqs Df 256) n).length := by
        rw [hproj]; ac_rfl
    _ ≤ marg4.length * (seqs (seqs Df 256) n).length := Nat.mul_le_mul_right _ hmarg_tail
    _ = (blockDrawSpace k s.q s.scale n Dr Df).length * Df.length := by
        rw [hsp, length_pairSpace base3 Df, length_pairSpace base3 (seqs (seqs Df 256) n)]
        rw [Nat.mul_assoc base3.length, Nat.mul_comm Df.length, ← Nat.mul_assoc]

/-- Union bound over all `n` seats and all active wrap coordinates on the joint `BlockDraw` space. -/
theorem slot_block_failure_of_cert (s : Setup k w) (n : Nat) (keys : Nat → Vec k)
    (Dr Df : List Int) (Br Bf D mgfRHi mgfFHi bits : Nat)
    (ship : Shipped s) (hD : 0 < D)
    (hauth : ∀ i < n, authentic s i (keys i) = true)
    (hDr_sym : Symm Dr) (hDr_bd : ∀ x ∈ Dr, x.natAbs ≤ Br)
    (hDr_mgf : MgfBound (D + 1) D (4 * Br) Dr (fun x => (4 : Int) * x) mgfRHi S64)
    (hDf_sym : Symm Df) (hDf_bd : ∀ x ∈ Df, x.natAbs ≤ Bf)
    (hDf_mgf : MgfBound (D + 1) D Bf Df (fun x => x) mgfFHi S64)
    (hcert : slotCertOk s.M k s.du (isCompact s.mode) D mgfRHi mgfFHi bits = true) :
    (blockDrawSpace k s.q s.scale n Dr Df).countP (fun ω => !blockDrawGood s n keys ω) * 2 ^ bits ≤
      n * (activeCoords s).length * (blockDrawSpace k s.q s.scale n Dr Df).length := by
  let events : List (BlockDraw → Bool) :=
    (List.range n).flatMap fun i =>
      (activeCoords s).map fun h =>
        fun ω => decide (thresh s + 1 ≤ (blockDrawNoise s keys i h ω).natAbs)
  have hlen : events.length = n * (activeCoords s).length := by
    unfold events
    rw [List.length_flatMap]
    have : ((List.range n).map fun _ => ((activeCoords s).map fun _ => ()).length).sum =
        n * (activeCoords s).length := by
      simpa [List.length_map, sumOver] using sumOver_const (activeCoords s).length (List.range n)
    simpa [List.length_map] using this
  have hsub : (blockDrawSpace k s.q s.scale n Dr Df).countP (fun ω => !blockDrawGood s n keys ω) ≤
      (blockDrawSpace k s.q s.scale n Dr Df).countP (fun ω => events.any (· ω)) := by
    apply countP_mono
    intro ω _ hbad
    rw [Bool.not_eq_true'] at hbad
    unfold blockDrawGood at hbad
    have hnotall : ¬ ((List.range n).all fun i =>
        (activeCoords s).all fun h => decide ((blockDrawNoise s keys i h ω).natAbs ≤ thresh s)) = true := by
      rw [hbad]; decide
    rw [List.all_eq_true] at hnotall
    rw [List.any_eq_true]
    have ⟨i, hi, hnoti⟩ : ∃ i ∈ List.range n,
        ¬ ((activeCoords s).all fun h => decide ((blockDrawNoise s keys i h ω).natAbs ≤ thresh s)) = true :=
      Classical.byContradiction fun h => hnotall fun i hi => Classical.byContradiction fun hn => h ⟨i, hi, hn⟩
    rw [List.all_eq_true] at hnoti
    have ⟨h, hh, hgt⟩ : ∃ h ∈ activeCoords s,
        ¬ decide ((blockDrawNoise s keys i h ω).natAbs ≤ thresh s) = true :=
      Classical.byContradiction fun hc => hnoti fun h hh => Classical.byContradiction fun hn => hc ⟨h, hh, hn⟩
    refine ⟨fun ω' => decide (thresh s + 1 ≤ (blockDrawNoise s keys i h ω').natAbs), ?_, ?_⟩
    · simp only [events, List.mem_flatMap, List.mem_map]
      exact ⟨i, hi, h, hh, rfl⟩
    · rw [decide_eq_true_eq] at hgt ⊢; omega
  have hunion := countP_any_uniform_le (l := blockDrawSpace k s.q s.scale n Dr Df) (bs := events)
    (N := 1) (D := 2 ^ bits) fun b hb => by
      simp only [events, List.mem_flatMap, List.mem_map] at hb
      obtain ⟨i, hi, h, _, rfl⟩ := hb
      have hi' : i < n := List.mem_range.mp hi
      simpa only [Nat.one_mul] using
        slot_coord_failure_of_cert s n keys Dr Df Br Bf D mgfRHi mgfFHi bits
          ship hD hDr_sym hDr_bd hDr_mgf hDf_sym hDf_bd hDf_mgf hcert hi' (hauth i hi') h
  rw [hlen, Nat.mul_one] at hunion
  exact Nat.le_trans (Nat.mul_le_mul_right _ hsub) hunion

/-- Certified `r`-distribution MGF bound for the deployed `σ_r = 15.9 / √(2π)` scale (41-step Rademacher, `σ² = 41 > 40.236`). -/
def slotMgfR (D : Nat) : Nat :=
  let rHi := ceilDiv ((D + 1) * S64) D
  let invHi := ceilDiv (D * S64) (D + 1)
  let step4Hi := ceilDiv (fpPowHi S64 rHi 3 4 + fpPowHi S64 invHi 3 4) 2
  fpPowHi S64 step4Hi 6 41

/-- Concrete 1024-step Rademacher flood MGF bound matching `flood_std` (`1024 * stepF^2 ≥ flood_std^2`). -/
def slotMgfFBin (D stepF : Nat) : Nat :=
  let rHi := ceilDiv ((D + 1) * S64) D
  let invHi := ceilDiv (D * S64) (D + 1)
  let stepfHi := ceilDiv (fpPowHi S64 rHi 18 stepF + fpPowHi S64 invHi 18 stepF) 2
  fpPowHi S64 stepfHi 11 1024

/-- Parameter tuple for one of the 12 shipped Construction S configurations. -/
structure ShippedCert where
  M : Nat
  k : Nat
  du : Nat
  nMax : Nat
  compact : Bool
  D : Nat
  stepF : Nat
  mgfFGauss : Nat
  coordBits : Nat

def shippedCerts : List ShippedCert :=
  [ ⟨8387584,  5, 13,  128, false,  19703,  7263, 29639173687970988467618040461039135671057450532864, 149⟩,
    ⟨8387584,  5, 13,  128, true,    6040,  2320, 10961844136944816293153549809010897230649803537383424, 243⟩,
    ⟨16776192, 5, 13,  512, false,  39405, 14525, 29796533839119302773921315261039032387568903651328, 150⟩,
    ⟨16776192, 5, 13,  512, true,   12079,  4639, 11169238670564188754011220345598025463208187827060736, 244⟩,
    ⟨33544192, 5, 13, 2048, false,  78816, 29049, 29508687478267495191814117161786773785598842896384, 149⟩,
    ⟨33544192, 5, 13, 2048, true,   24156,  9277, 11345123925997341624224018942125572021194330193526784, 244⟩,
    ⟨8387584,  4, 12,  128, false,  32145,  6496, 22118610831280628984170151936, 90⟩,
    ⟨8387584,  4, 12,  128, true,   13023,  2075, 8060238596824851915210752, 111⟩,
    ⟨16776192, 4, 12,  512, false,  64290, 12991, 22125804053049256040495841280, 90⟩,
    ⟨16776192, 4, 12,  512, true,   26046,  4149, 8064258606083171225174016, 111⟩,
    ⟨33544192, 4, 12, 2048, false, 128569, 25982, 22208707250676983370751148032, 90⟩,
    ⟨33544192, 4, 12, 2048, true,   52083,  8297, 8102561156698647451140096, 111⟩ ]

private def certValid (c : ShippedCert) : Bool :=
  decide (0 < c.D ∧ c.stepF < 2 ^ 18 ∧ slotMgfFBin c.D c.stepF ≤ c.mgfFGauss) &&
  slotCertOk c.M c.k c.du c.compact c.D (slotMgfR c.D) c.mgfFGauss c.coordBits

theorem shippedCerts_all_valid : shippedCerts.all certValid = true := by
  decide +kernel

/-- **General shipped-parameter failure bound**: for any of the 12 shipped Construction S
parameter sets `c ∈ shippedCerts`, any `n` authentic seat release keys (`‖z‖∞ ≤ 4, ‖u - Aᵀz‖∞ ≤ 4`),
and any symmetric finite `(Dr, Df)` whose MGF meets the deployed Gaussian certificate
`(slotMgfR c.D, c.mgfFGauss)`, the joint `n`-seat wrap failure rate is at most
`n * activeCoords / 2 ^ c.coordBits` (`≤ 2^-230` at `k=5, n=128, compact`; `≤ 2^-130` across all
`n=2048` seats in `k=5` direct/rom48). -/
theorem slot_shipped_failure_le (c : ShippedCert) (hc : c ∈ shippedCerts)
    (s : Setup c.k w) (n : Nat) (keys : Nat → Vec c.k)
    (Dr Df : List Int) (Br Bf : Nat)
    (ship : Shipped s) (hM : s.M = c.M) (hdu : s.du = c.du) (hmode : isCompact s.mode = c.compact)
    (hauth : ∀ i < n, authentic s i (keys i) = true)
    (hDr_sym : Symm Dr) (hDr_bd : ∀ x ∈ Dr, x.natAbs ≤ Br)
    (hDr_mgf : MgfBound (c.D + 1) c.D (4 * Br) Dr (fun x => (4 : Int) * x) (slotMgfR c.D) S64)
    (hDf_sym : Symm Df) (hDf_bd : ∀ x ∈ Df, x.natAbs ≤ Bf)
    (hDf_mgf : MgfBound (c.D + 1) c.D Bf Df (fun x => x) c.mgfFGauss S64) :
    (blockDrawSpace c.k s.q s.scale n Dr Df).countP (fun ω => !blockDrawGood s n keys ω) *
      2 ^ c.coordBits ≤
      n * (activeCoords s).length * (blockDrawSpace c.k s.q s.scale n Dr Df).length := by
  have hv := List.all_eq_true.mp shippedCerts_all_valid c hc
  unfold certValid at hv
  rw [Bool.and_eq_true] at hv
  have h1 := of_decide_eq_true hv.1
  have h2 : slotCertOk s.M c.k s.du (isCompact s.mode) c.D (slotMgfR c.D) c.mgfFGauss c.coordBits = true := by
    rw [hM, hdu, hmode]; exact hv.2
  exact slot_block_failure_of_cert s n keys Dr Df Br Bf c.D (slotMgfR c.D) c.mgfFGauss c.coordBits
    ship h1.1 hauth hDr_sym hDr_bd hDr_mgf hDf_sym hDf_bd hDf_mgf h2

/-- **Unconditional concrete discrete-sampler failure bound** across all 12 shipped Construction S
configurations: instantiating `(Dr, Df)` with the concrete symmetric Rademacher sums of variance
`41 > (15.9/√(2π))²` and `1024 * stepF² ≥ flood_std²` requires **zero** external distribution
assumptions. -/
theorem slot_shipped_rademacher_failure_le (c : ShippedCert) (hc : c ∈ shippedCerts)
    (s : Setup c.k w) (n : Nat) (keys : Nat → Vec c.k)
    (ship : Shipped s) (hM : s.M = c.M) (hdu : s.du = c.du) (hmode : isCompact s.mode = c.compact)
    (hauth : ∀ i < n, authentic s i (keys i) = true) :
    let Dr := rademacherDist 41 1
    let Df := rademacherDist 1024 c.stepF
    (blockDrawSpace c.k s.q s.scale n Dr Df).countP (fun ω => !blockDrawGood s n keys ω) *
      2 ^ c.coordBits ≤
      n * (activeCoords s).length * (blockDrawSpace c.k s.q s.scale n Dr Df).length := by
  intro Dr Df
  have hv := List.all_eq_true.mp shippedCerts_all_valid c hc
  unfold certValid at hv
  rw [Bool.and_eq_true] at hv
  have ⟨hD, hstep, hbin⟩ := of_decide_eq_true hv.1
  have hS : 0 < S64 := by decide
  have hQP : c.D ≤ c.D + 1 := Nat.le_succ c.D
  have hDr_mgf : MgfBound (c.D + 1) c.D (4 * (41 * 1)) Dr (fun x => (4 : Int) * x) (slotMgfR c.D) S64 := by
    have h := rademacherDist_mgf_of_fp (P := c.D + 1) (Q := c.D) (S := S64)
      (scaleC := 4) (step := 1) (m := 41) (fuelStep := 3) (fuelM := 6)
      hD hQP hS (by decide) (by decide)
    change MgfBound (c.D + 1) c.D (4 * (41 * 1)) (rademacherDist 41 1) (fun x => ((4 : Nat) : Int) * x) (slotMgfR c.D) S64
    unfold slotMgfR
    simpa only [show 41 * (4 * 1) = 4 * (41 * 1) by decide, Nat.mul_one] using h
  have hDf_mgf : MgfBound (c.D + 1) c.D (1024 * c.stepF) Df (fun x => x) c.mgfFGauss S64 := by
    have h := rademacherDist_mgf_of_fp (P := c.D + 1) (Q := c.D) (S := S64)
      (scaleC := 1) (step := c.stepF) (m := 1024) (fuelStep := 18) (fuelM := 11)
      hD hQP hS (by omega) (by decide)
    have h' : MgfBound (c.D + 1) c.D (1024 * c.stepF) Df (fun x => x) (slotMgfFBin c.D c.stepF) S64 := by
      unfold slotMgfFBin Df
      simpa only [Nat.one_mul, Int.ofNat_one, Int.one_mul] using h
    exact h'.mono_num hbin
  exact slot_shipped_failure_le c hc s n keys Dr Df (41 * 1) (1024 * c.stepF)
    ship hM hdu hmode hauth
    (rademacherDist_symm 41 1) (rademacherDist_bound 41 1) hDr_mgf
    (rademacherDist_symm 1024 c.stepF) (rademacherDist_bound 1024 c.stepF) hDf_mgf

/-- Rank-5 `Mode::RomCompact` at `N ≤ 128` (`q = 33,550,337`): failure across all `N` seats is `≤ 2^-230`. -/
theorem slot_k5_n128_compact_failure_le (s : Setup 5 w) (n : Nat) (hn : n ≤ 128)
    (keys : Nat → Vec 5) (ship : Shipped s) (hM : s.M = 8387584) (hdu : s.du = 13)
    (hmode : s.mode = .compact) (hauth : ∀ i < n, authentic s i (keys i) = true) :
    let Dr := rademacherDist 41 1
    let Df := rademacherDist 1024 2320
    (blockDrawSpace 5 s.q s.scale n Dr Df).countP (fun ω => !blockDrawGood s n keys ω) * 2 ^ 230 ≤
      (blockDrawSpace 5 s.q s.scale n Dr Df).length := by
  intro Dr Df
  let c : ShippedCert :=
    ⟨8387584, 5, 13, 128, true, 6040, 2320, 10961844136944816293153549809010897230649803537383424, 243⟩
  have hc : c ∈ shippedCerts := List.mem_cons_of_mem _ List.mem_cons_self
  have h := slot_shipped_rademacher_failure_le c hc s n keys ship hM hdu (by rw [hmode]; rfl) hauth
  have hac : (activeCoords s).length = 64 := by
    unfold activeCoords; rw [hmode, List.length_map, List.length_finRange]
  rw [hac] at h
  have hpow : 2 ^ 243 = 2 ^ 13 * 2 ^ 230 := by decide
  have hn64 : n * 64 ≤ 2 ^ 13 := by omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2 ^ 13)
  calc 2 ^ 13 * ((blockDrawSpace 5 s.q s.scale n Dr Df).countP (fun ω => !blockDrawGood s n keys ω) * 2 ^ 230)
      = (blockDrawSpace 5 s.q s.scale n Dr Df).countP (fun ω => !blockDrawGood s n keys ω) * 2 ^ 243 := by
        rw [hpow, Nat.mul_comm (2 ^ 13), Nat.mul_assoc, Nat.mul_comm (2 ^ 230)]
    _ ≤ n * 64 * (blockDrawSpace 5 s.q s.scale n Dr Df).length := h
    _ ≤ 2 ^ 13 * (blockDrawSpace 5 s.q s.scale n Dr Df).length := Nat.mul_le_mul_right _ hn64

/-- Rank-5 `Mode::RomCompact` at `N ≤ 2048` (`q = 134,176,769`): failure across all `N` seats is `≤ 2^-227`. -/
theorem slot_k5_n2048_compact_failure_le (s : Setup 5 w) (n : Nat) (hn : n ≤ 2048)
    (keys : Nat → Vec 5) (ship : Shipped s) (hM : s.M = 33544192) (hdu : s.du = 13)
    (hmode : s.mode = .compact) (hauth : ∀ i < n, authentic s i (keys i) = true) :
    let Dr := rademacherDist 41 1
    let Df := rademacherDist 1024 9277
    (blockDrawSpace 5 s.q s.scale n Dr Df).countP (fun ω => !blockDrawGood s n keys ω) * 2 ^ 227 ≤
      (blockDrawSpace 5 s.q s.scale n Dr Df).length := by
  intro Dr Df
  let c : ShippedCert :=
    ⟨33544192, 5, 13, 2048, true, 24156, 9277, 11345123925997341624224018942125572021194330193526784, 244⟩
  have hc : c ∈ shippedCerts :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have h := slot_shipped_rademacher_failure_le c hc s n keys ship hM hdu (by rw [hmode]; rfl) hauth
  have hac : (activeCoords s).length = 64 := by
    unfold activeCoords; rw [hmode, List.length_map, List.length_finRange]
  rw [hac] at h
  have hpow : 2 ^ 244 = 2 ^ 17 * 2 ^ 227 := by decide
  have hn64 : n * 64 ≤ 2 ^ 17 := by omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2 ^ 17)
  calc 2 ^ 17 * ((blockDrawSpace 5 s.q s.scale n Dr Df).countP (fun ω => !blockDrawGood s n keys ω) * 2 ^ 227)
      = (blockDrawSpace 5 s.q s.scale n Dr Df).countP (fun ω => !blockDrawGood s n keys ω) * 2 ^ 244 := by
        rw [hpow, Nat.mul_comm (2 ^ 17), Nat.mul_assoc, Nat.mul_comm (2 ^ 227)]
    _ ≤ n * 64 * (blockDrawSpace 5 s.q s.scale n Dr Df).length := h
    _ ≤ 2 ^ 17 * (blockDrawSpace 5 s.q s.scale n Dr Df).length := Nat.mul_le_mul_right _ hn64

/-- Rank-5 `Mode::Ramp / Exact128 / Rom48` at `N ≤ 2048` (`q = 134,176,769`): failure across all `N` seats is `≤ 2^-130`. -/
theorem slot_k5_n2048_direct_failure_le (s : Setup 5 w) (n : Nat) (hn : n ≤ 2048)
    (keys : Nat → Vec 5) (ship : Shipped s) (hM : s.M = 33544192) (hdu : s.du = 13)
    (hmode : isCompact s.mode = false) (hauth : ∀ i < n, authentic s i (keys i) = true) :
    let Dr := rademacherDist 41 1
    let Df := rademacherDist 1024 29049
    (blockDrawSpace 5 s.q s.scale n Dr Df).countP (fun ω => !blockDrawGood s n keys ω) * 2 ^ 130 ≤
      (blockDrawSpace 5 s.q s.scale n Dr Df).length := by
  intro Dr Df
  let c : ShippedCert :=
    ⟨33544192, 5, 13, 2048, false, 78816, 29049, 29508687478267495191814117161786773785598842896384, 149⟩
  have hc : c ∈ shippedCerts :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h := slot_shipped_rademacher_failure_le c hc s n keys ship hM hdu hmode hauth
  have hac : (activeCoords s).length ≤ 256 := by
    unfold activeCoords
    cases s.mode
    · rw [List.length_finRange]; exact Nat.le_refl _
    · rw [List.length_map, List.length_finRange]; decide
    · rw [List.length_map, List.length_finRange]; decide
  have hpow : 2 ^ 149 = 2 ^ 19 * 2 ^ 130 := by decide
  have hn256 : n * (activeCoords s).length ≤ 2 ^ 19 := by
    calc n * (activeCoords s).length ≤ 2048 * 256 := Nat.mul_le_mul hn hac
      _ = 2 ^ 19 := by decide
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2 ^ 19)
  calc 2 ^ 19 * ((blockDrawSpace 5 s.q s.scale n Dr Df).countP (fun ω => !blockDrawGood s n keys ω) * 2 ^ 130)
      = (blockDrawSpace 5 s.q s.scale n Dr Df).countP (fun ω => !blockDrawGood s n keys ω) * 2 ^ 149 := by
        rw [hpow, Nat.mul_comm (2 ^ 19), Nat.mul_assoc, Nat.mul_comm (2 ^ 130)]
    _ ≤ n * (activeCoords s).length * (blockDrawSpace 5 s.q s.scale n Dr Df).length := h
    _ ≤ 2 ^ 19 * (blockDrawSpace 5 s.q s.scale n Dr Df).length := Nat.mul_le_mul_right _ hn256

/-! ### Zero-rounding-heuristic actual-`margin` failure bounds for `Setup::register` 4-ternary keys

For any sender coins `c` inside the deterministic 52-bit IEEE-754 Box–Muller range of
`slot_encrypt/cipher.rs::normals` (`|r|, |e| ≤ 55`, `|flood| ≤ floodMax`, where
`√(-2 ln(2⁻⁵³)) < 8.572`), the actual deterministic `c₁` rounding error satisfies
`|c1Round s c j l| ≤ rmax` (`c1_round_bound`) with no independence or uniform-rounding
assumption. Averaging directly over the exact `Setup::register` 4-ternary key distribution
(`z = x₁ + x₂ + x₃ + c·y`, `e_p = x'₁ + x'₂ + x'₃ + c·y'`, each summand uniform in `{-1, 0, 1}`)
bounds the failure of the actual `SlotWraps.margin` across all 12 shipped parameter sets
(`≤ 2⁻³⁷⁷`..`2⁻⁴⁰⁶` for rank-5 `RomCompact`; `≤ 2⁻²¹⁷`..`2⁻²²²` for rank-5 `direct/Rom48`). -/

def tern1 : List Int := [-1, 0, 1]
def tern4 : List Int := (seqs tern1 4).map List.sum

theorem tern1_symm : Symm tern1 := symm_of_rev _ (by decide)
theorem tern4_symm : Symm tern4 := tern1_symm.seqs_sum 4

theorem tern4_bound : ∀ x ∈ tern4, x.natAbs ≤ 4 := by
  intro x hx
  obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hl, hm⟩ := mem_seqs hxs
  have hsum : ∀ ys : List Int, (∀ y ∈ ys, y.natAbs ≤ 1) → ys.sum.natAbs ≤ ys.length := by
    intro ys
    induction ys with
    | nil => intro _; simp
    | cons y ys ih =>
      intro hy
      have h0 := hy y (by simp)
      have hr := ih fun z hz => hy z (by simp [hz])
      rw [List.sum_cons, List.length_cons]; omega
  have := hsum xs fun y hy => by
    have hmem := hm y hy
    simp only [tern1, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> decide
  omega

def tern4MgfHi (D A : Nat) : Nat :=
  let rHi := ceilDiv ((D + 1) * S64) D
  let invHi := ceilDiv (D * S64) (D + 1)
  let one := ceilDiv (fpPowHi S64 rHi 18 A + S64 + fpPowHi S64 invHi 18 A) 3
  fpPowHi S64 one 3 4

theorem tern4_mgf_of_fp {D A : Nat} (hD : 0 < D) (hA18 : A < 2 ^ 18) :
    MgfBound (D + 1) D (4 * A) tern4 (fun x => (A : Int) * x) (tern4MgfHi D A) S64 := by
  have hS : 0 < S64 := by decide
  have hP : 0 < D + 1 := by omega
  let rHi := ceilDiv ((D + 1) * S64) D
  let invHi := ceilDiv (D * S64) (D + 1)
  let one := ceilDiv (fpPowHi S64 rHi 18 A + S64 + fpPowHi S64 invHi 18 A) 3
  have hrHi : (D + 1) * S64 ≤ rHi * D := ceilDiv_sound hD _
  have hinvHi : D * S64 ≤ invHi * (D + 1) := ceilDiv_sound hP _
  have hpos := fpPowHi_sound hS hrHi 18 A hA18
  have hneg := fpPowHi_sound hS hinvHi 18 A hA18
  have h1 : MgfBound (D + 1) D A tern1 (fun x => (A : Int) * x) one S64 := by
    unfold MgfBound
    simp only [tern1, sumOver_cons, sumOver_nil, Nat.add_zero, List.length_cons, List.length_nil]
    have e1 : expW (D + 1) D A ((A : Int) * -1) = D ^ (2 * A) := by
      unfold expW
      have ha : ((A : Int) * -1 + ↑A).toNat = 0 := by omega
      have hb : (↑A - (A : Int) * -1).toNat = 2 * A := by omega
      rw [ha, hb, Nat.pow_zero, Nat.one_mul]
    have e2 : expW (D + 1) D A ((A : Int) * 0) = (D + 1) ^ A * D ^ A := by
      rw [Int.mul_zero, expW_zero]
    have e3 : expW (D + 1) D A ((A : Int) * 1) = (D + 1) ^ (2 * A) := by
      unfold expW
      have ha : ((A : Int) * 1 + ↑A).toNat = 2 * A := by omega
      have hb : (↑A - (A : Int) * 1).toNat = 0 := by omega
      rw [ha, hb, Nat.pow_zero, Nat.mul_one]
    rw [e1, e2, e3]
    have hq2 : D ^ (2 * A) * S64 ≤ fpPowHi S64 invHi 18 A * ((D + 1) ^ A * D ^ A) := by
      rw [Nat.two_mul, Nat.pow_add]
      calc D ^ A * D ^ A * S64 = (D ^ A * S64) * D ^ A := by ac_rfl
        _ ≤ (fpPowHi S64 invHi 18 A * (D + 1) ^ A) * D ^ A := Nat.mul_le_mul_right _ hneg
        _ = fpPowHi S64 invHi 18 A * ((D + 1) ^ A * D ^ A) := by ac_rfl
    have hp2 : (D + 1) ^ (2 * A) * S64 ≤ fpPowHi S64 rHi 18 A * ((D + 1) ^ A * D ^ A) := by
      rw [Nat.two_mul, Nat.pow_add]
      calc (D + 1) ^ A * (D + 1) ^ A * S64 = ((D + 1) ^ A * S64) * (D + 1) ^ A := by ac_rfl
        _ ≤ (fpPowHi S64 rHi 18 A * D ^ A) * (D + 1) ^ A := Nat.mul_le_mul_right _ hpos
        _ = fpPowHi S64 rHi 18 A * ((D + 1) ^ A * D ^ A) := by ac_rfl
    have hone : fpPowHi S64 rHi 18 A + S64 + fpPowHi S64 invHi 18 A ≤ one * 3 :=
      ceilDiv_sound (by decide : 0 < 3) _
    calc (D ^ (2 * A) + ((D + 1) ^ A * D ^ A + (D + 1) ^ (2 * A))) * S64
        = D ^ (2 * A) * S64 + (D + 1) ^ A * D ^ A * S64 + (D + 1) ^ (2 * A) * S64 := by
          rw [Nat.add_mul, Nat.add_mul]; omega
      _ ≤ fpPowHi S64 invHi 18 A * ((D + 1) ^ A * D ^ A) + S64 * ((D + 1) ^ A * D ^ A) +
            fpPowHi S64 rHi 18 A * ((D + 1) ^ A * D ^ A) := by
          have hm : (D + 1) ^ A * D ^ A * S64 = S64 * ((D + 1) ^ A * D ^ A) := Nat.mul_comm _ _
          omega
      _ = (fpPowHi S64 rHi 18 A + S64 + fpPowHi S64 invHi 18 A) * ((D + 1) ^ A * D ^ A) := by
          rw [Nat.add_mul, Nat.add_mul]; omega
      _ ≤ (one * 3) * ((D + 1) ^ A * D ^ A) := Nat.mul_le_mul_right _ hone
      _ = one * (3 * ((D + 1) ^ A * D ^ A)) := by ac_rfl
  have hlin := MgfBound.linComb_of_each (c := fun _ : Fin 4 => (A : Int)) (U := tern1) (B := A)
    (fun _ x hx => by
      simp only [tern1, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp)
    (fun _ => h1)
  have heq : MgfBound (D + 1) D (4 * A) tern4 (fun x => (A : Int) * x) (one ^ 4) (S64 ^ 4) := by
    unfold MgfBound at hlin ⊢
    unfold tern4
    rw [sumOver_map, List.length_map]
    have hcongr : sumOver (seqs tern1 4) (fun xs => expW (D + 1) D (4 * A) ((A : Int) * xs.sum)) =
        sumOver (seqs tern1 4) (fun xs => expW (D + 1) D (4 * A) (linComb 4 (fun _ => (A : Int)) xs)) := by
      apply sumOver_congr
      intro xs hxs
      obtain ⟨hl, _⟩ := mem_seqs hxs
      congr 1
      have haux : ∀ (r : Nat) (ys : List Int), ys.length = r →
          (A : Int) * ys.sum = linComb r (fun _ => (A : Int)) ys := by
        intro r
        induction r with
        | zero => intro ys hyl; cases ys with | nil => simp [linComb] | cons _ _ => simp at hyl
        | succ r ih =>
          intro ys hyl
          cases ys with
          | nil => simp at hyl
          | cons y ys =>
            rw [linComb_succ, List.sum_cons, Int.mul_add]
            congr 1
            exact ih ys (by simp at hyl; exact hyl)
      exact haux 4 xs hl
    rwa [hcongr]
  have hpow : one ^ 4 * S64 ≤ fpPowHi S64 one 3 4 * S64 ^ 4 :=
    fpPowHi_sound hS (Nat.le_refl _) 3 4 (by decide)
  exact heq.of_rat (Nat.pow_pos hS) hpow

/-- Deterministic 52-bit IEEE-754 Box–Muller support bound for `slot_encrypt/cipher.rs::normals`
(`uniform ≥ 2⁻⁵³ ⇒ √(-2 ln uniform) ≤ 8.572`, so `|r|, |e| ≤ 55` and `|flood| ≤ floodMax`). -/
def BoxMullerRange (c : Coins k w) (i floodMax : Nat) : Prop :=
  (∀ j l, (c.r j l).natAbs ≤ 55) ∧
  (∀ j l, (c.e j l).natAbs ≤ 55) ∧
  (∀ h : Fin 256, (c.flood i h).natAbs ≤ floodMax)

def regKeySpace (k : Nat) : List (List Int × List Int) :=
  pairSpace (seqs tern4 (k * 256)) (seqs tern4 (k * 256))

def setupWithRegKey (s : Setup k w) (i : Nat) (ω : List Int × List Int) : Setup k w :=
  { s with
    publicKey := fun j =>
      if j = i then fun a l => mv (tr s.matrix) (vecOfList k ω.1) a l + vecOfList k ω.2 a l
      else s.publicKey j }

theorem setupWithRegKey_authentic (s : Setup k w) (i : Nat) (ω : List Int × List Int)
    (hω : ω ∈ regKeySpace k) :
    authentic (setupWithRegKey s i ω) i (vecOfList k ω.1) = true := by
  obtain ⟨hz, hep⟩ := mem_pairSpace.mp hω
  obtain ⟨hlz, hmz⟩ := mem_seqs hz
  obtain ⟨hlep, hmep⟩ := mem_seqs hep
  have hq : 17 ≤ s.q := by have := s.large; unfold Setup.q; omega
  simp only [authentic, List.all_eq_true]
  intro j _ l _
  have hidx : j.val * 256 + l.val < k * 256 := by
    have : (j.val + 1) * 256 ≤ k * 256 := Nat.mul_le_mul_right 256 j.isLt
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hzb : (vecOfList k ω.1 j l).natAbs ≤ 4 := by
    unfold vecOfList
    have hi : j.val * 256 + l.val < ω.1.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact tern4_bound _ (hmz _ (List.getElem_mem hi))
  have hepb : (vecOfList k ω.2 j l).natAbs ≤ 4 := by
    unfold vecOfList
    have hi : j.val * 256 + l.val < ω.2.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact tern4_bound _ (hmep _ (List.getElem_mem hi))
  have hq_eq : (setupWithRegKey s i ω).q = s.q := rfl
  rw [hq_eq]
  simp only [setupWithRegKey, ↓reduceIte]
  have hsub : mv (tr s.matrix) (vecOfList k ω.1) j l + vecOfList k ω.2 j l -
      dot (fun a => s.matrix a j) (vecOfList k ω.1) l = vecOfList k ω.2 j l := by
    change dot (fun a => s.matrix a j) (vecOfList k ω.1) l + vecOfList k ω.2 j l -
      dot (fun a => s.matrix a j) (vecOfList k ω.1) l = vecOfList k ω.2 j l
    omega
  rw [hsub, center_small (q := s.q) (y := vecOfList k ω.2 j l) rfl (by omega) (by omega)]
  exact decide_eq_true (by omega)

structure HonestRegCert where
  M : Nat
  k : Nat
  du : Nat
  nMax : Nat
  compact : Bool
  floodMax : Nat
  D : Nat
  coordBits : Nat

def honestRegCertOk (c : HonestRegCert) : Bool :=
  let q := 4 * c.M + 1
  let c1Du := c.du + if c.compact then 1 else 0
  let scale := 2 ^ c1Du
  let rmax := (2 * c.M + scale / 2) / scale
  let thr := if c.compact then (q - 7) / 16 else (c.M - 1) - (c.M + 1) / 2
  let rem := thr - c.floodMax
  let rLo := ((c.D + 1) * S64) / c.D
  let perUnit := mulHi S64 (tern4MgfHi c.D 55) (tern4MgfHi c.D (rmax + 55))
  let mgfTot := fpPowHi S64 perUnit 11 (c.k * 256)
  let thrLo := fpPowLo S64 rLo 25 (rem + 1)
  decide (0 < c.D ∧ c.floodMax < thr ∧ rmax + 55 < 2 ^ 18 ∧ 2 * 2 ^ c.coordBits * mgfTot ≤ thrLo)

def honestRegCerts : List HonestRegCert :=
  [ ⟨8387584,  5, 13,  128, false, 1991949,  6861, 232⟩,
    ⟨8387584,  5, 13,  128, true,   636102,  2727, 390⟩,
    ⟨16776192, 5, 13,  512, false, 3983896, 13357, 238⟩,
    ⟨16776192, 5, 13,  512, true,  1272202,  5170, 412⟩,
    ⟨33544192, 5, 13, 2048, false, 7967790, 26356, 241⟩,
    ⟨33544192, 5, 13, 2048, true,  2544403, 10065, 423⟩,
    ⟨8387584,  4, 12,  128, false, 1781653, 19510,  88⟩,
    ⟨8387584,  4, 12,  128, true,   568947,  7909, 139⟩,
    ⟨16776192, 4, 12,  512, false, 3563305, 38495,  89⟩,
    ⟨16776192, 4, 12,  512, true,  1137892, 15398, 143⟩,
    ⟨33544192, 4, 12, 2048, false, 7126608, 76460,  90⟩,
    ⟨33544192, 4, 12, 2048, true,  2275783, 30382, 144⟩ ]

theorem honestRegCerts_all_valid : honestRegCerts.all honestRegCertOk = true := by
  decide +kernel

/-- **Zero-rounding-heuristic actual-`margin` failure bound across all 12 shipped configurations**:
for EVERY `c : Coins` in `cipher.rs`'s deterministic 52-bit Box–Muller range (`|r|, |e| ≤ 55`,
`|flood| ≤ floodMax`) — with NO independent-rounding assumption and NO distribution assumption on
`c` — averaging over honest `Setup::register` 4-ternary keys bounds failure of the actual
`SlotWraps.margin` by `(activeCoords s).length / 2 ^ hc.coordBits` per seat (`≤ 2⁻³⁸⁴`..`2⁻⁴¹⁷`
for rank-5 `RomCompact`; `≤ 2⁻²²⁴`..`2⁻²³³` for rank-5 `direct/Rom48`). -/
theorem slot_honest_reg_actual_margin_failure_le (hc : HonestRegCert) (hmem : hc ∈ honestRegCerts)
    (s : Setup hc.k w) (c : Coins hc.k w) (i : Nat) (a : Row w)
    (ship : Shipped s) (hM : s.M = hc.M) (hdu : s.du = hc.du) (hmode : isCompact s.mode = hc.compact)
    (hbm : BoxMullerRange c i hc.floodMax) :
    (regKeySpace hc.k).countP
      (fun ω => !margin (setupWithRegKey s i ω) c i (vecOfList hc.k ω.1) a) * 2 ^ hc.coordBits ≤
      (activeCoords s).length * (regKeySpace hc.k).length := by
  have hv := of_decide_eq_true (List.all_eq_true.mp honestRegCerts_all_valid hc hmem)
  have hD : 0 < hc.D := hv.1
  have hS : 0 < S64 := by decide
  have hQP : hc.D ≤ hc.D + 1 := Nat.le_succ hc.D
  have hscale_eq : s.scale = 2 ^ (s.du + if isCompact s.mode then 1 else 0) := by
    unfold Setup.scale isCompact; cases s.mode <;> rfl
  have hscale_ge2 : 2 ≤ s.scale := by
    rw [hscale_eq]
    have hdu' : 12 ≤ s.du := by rcases ship.2.1 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
    exact Nat.le_trans (by decide : 2 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by decide) (by omega))
  have hscale_even : s.scale % 2 = 0 := by
    rw [hscale_eq]
    have hdu' : 1 ≤ s.du + if isCompact s.mode then 1 else 0 := by
      rcases ship.2.1 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
    obtain ⟨m, hm⟩ : ∃ m, s.du + (if isCompact s.mode then 1 else 0) = m + 1 :=
      ⟨s.du + (if isCompact s.mode then 1 else 0) - 1, by omega⟩
    rw [hm, Nat.pow_succ]; omega
  have h2scale_le : 2 * s.scale ≤ 4 * s.M + 1 := by
    rw [hscale_eq]
    rcases ship.1 with hm | hm | hm <;> rcases ship.2.1 with ⟨_, hd⟩ | ⟨_, hd⟩ <;>
      cases s.mode <;> simp [hm, hd, isCompact]
  have hk256 : hc.k * 256 < 2 ^ 11 := by rcases ship.2.1 with ⟨hk, _⟩ | ⟨hk, _⟩ <;> omega
  have hthr_eq : thresh s = if isCompact s.mode then (s.q - 7) / 16 else (s.M - 1) - (s.M + 1) / 2 := by
    unfold thresh isCompact; cases s.mode <;> rfl
  let rmax := (2 * s.M + s.scale / 2) / s.scale
  let rem := thresh s - hc.floodMax
  have hrmax_eq : rmax = (2 * hc.M + (2 ^ (hc.du + if hc.compact then 1 else 0)) / 2) /
      (2 ^ (hc.du + if hc.compact then 1 else 0)) := by
    unfold rmax; rw [hscale_eq, hM, hdu, hmode]
  have hthr_hc : thresh s = if hc.compact then (4 * hc.M + 1 - 7) / 16 else (hc.M - 1) - (hc.M + 1) / 2 := by
    rw [hthr_eq, hmode]; unfold Setup.q; rw [hM]
  have hfl_lt : hc.floodMax < thresh s := by rw [hthr_hc]; exact hv.2.1
  have hrmax18 : rmax + 55 < 2 ^ 18 := by rw [hrmax_eq]; exact hv.2.2.1
  have hrem25 : rem + 1 < 2 ^ 25 := by
    unfold rem; rw [hthr_hc]
    rcases ship.1 with hm | hm | hm <;> rw [← hM] <;> cases hc.compact <;> simp [hm] <;> omega
  -- Actual deterministic `c.e + c1Round s c` is bounded by `rmax + 55` at every `(j, l)`!
  let ec : Vec hc.k := fun j l => c.e j l + c1Round s c j l
  have hec_bd : ∀ j l, (ec j l).natAbs ≤ rmax + 55 := fun j l => by
    have h1 := hbm.2.1 j l
    have h2 : (c1Round s c j l).natAbs ≤ rmax :=
      c1_round_bound s.large hscale_ge2 hscale_even h2scale_le _
    unfold ec; omega
  -- For each active coord `h`, bound the key-draw count where `|dot ep r h - dot ec z h| ≥ rem + 1`.
  let fCoord (h : Fin 256) (ω : List Int × List Int) : Int :=
    linComb (hc.k * 256) (fun m => -dotCoeff ec h m) ω.1 +
    linComb (hc.k * 256) (dotCoeff c.r h) ω.2
  have hcoord : ∀ h ∈ activeCoords s,
      (regKeySpace hc.k).countP (fun ω => decide (rem + 1 ≤ (fCoord h ω).natAbs)) * 2 ^ hc.coordBits ≤
        (regKeySpace hc.k).length := by
    intro h _
    have hm_ep_t := tern4_mgf_of_fp hD (by decide : 55 < 2 ^ 18)
    have hm_z_t := tern4_mgf_of_fp hD hrmax18
    let perUnit := mulHi S64 (tern4MgfHi hc.D 55) (tern4MgfHi hc.D (rmax + 55))
    let mgfTot := fpPowHi S64 perUnit 11 (hc.k * 256)
    have hmgf_sgn : ∀ sgn : Bool,
        MgfBound (hc.D + 1) hc.D ((hc.k * 256) * (4 * (rmax + 55)) + (hc.k * 256) * (4 * 55))
          (regKeySpace hc.k) (fun ω => if sgn then fCoord h ω else -fCoord h ω) mgfTot S64 := by
      intro sgn
      let cZ : Fin (hc.k * 256) → Int := fun m => if sgn then -dotCoeff ec h m else dotCoeff ec h m
      let cE : Fin (hc.k * 256) → Int := fun m => if sgn then dotCoeff c.r h m else -dotCoeff c.r h m
      have hcZ : ∀ m, (cZ m).natAbs ≤ rmax + 55 := fun m => by
        cases sgn <;> simp only [cZ, ↓reduceIte, Bool.false_eq_true, Int.natAbs_neg] <;>
          exact dotCoeff_natAbs_le hec_bd h m
      have hcE : ∀ m, (cE m).natAbs ≤ 55 := fun m => by
        cases sgn <;> simp only [cE, ↓reduceIte, Bool.false_eq_true, Int.natAbs_neg] <;>
          exact dotCoeff_natAbs_le hbm.1 h m
      have hmZ : MgfBound (hc.D + 1) hc.D ((hc.k * 256) * (4 * (rmax + 55))) (seqs tern4 (hc.k * 256))
          (linComb (hc.k * 256) cZ) ((tern4MgfHi hc.D (rmax + 55)) ^ (hc.k * 256)) (S64 ^ (hc.k * 256)) := by
        refine MgfBound.linComb_of_each (fun m x hx => by
            rw [Int.natAbs_mul, Nat.mul_comm 4]
            exact Nat.mul_le_mul (hcZ m) (tern4_bound x hx)) fun m => ?_
        unfold MgfBound at hm_z_t ⊢
        exact Nat.le_trans (Nat.mul_le_mul_right S64 (tern4_symm.scale_le hQP tern4_bound (hcZ m)
          (Nat.le_of_eq (Nat.mul_comm (rmax + 55) 4)))) hm_z_t
      have hmE : MgfBound (hc.D + 1) hc.D ((hc.k * 256) * (4 * 55)) (seqs tern4 (hc.k * 256))
          (linComb (hc.k * 256) cE) ((tern4MgfHi hc.D 55) ^ (hc.k * 256)) (S64 ^ (hc.k * 256)) := by
        refine MgfBound.linComb_of_each (fun m x hx => by
            rw [Int.natAbs_mul, Nat.mul_comm 4]
            exact Nat.mul_le_mul (hcE m) (tern4_bound x hx)) fun m => ?_
        unfold MgfBound at hm_ep_t ⊢
        exact Nat.le_trans (Nat.mul_le_mul_right S64 (tern4_symm.scale_le hQP tern4_bound (hcE m)
          (Nat.le_of_eq (Nat.mul_comm 55 4)))) hm_ep_t
      have hpair := hmZ.add
        (fun xs hxs => linComb_natAbs_le _ _ cZ xs fun m => by
          obtain ⟨hl, hm⟩ := mem_seqs hxs; have hm' : m.val < xs.length := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some]
          rw [Int.natAbs_mul, Nat.mul_comm 4]
          exact Nat.mul_le_mul (hcZ m) (tern4_bound _ (hm _ (List.getElem_mem hm'))))
        (fun xs hxs => linComb_natAbs_le _ _ cE xs fun m => by
          obtain ⟨hl, hm⟩ := mem_seqs hxs; have hm' : m.val < xs.length := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some]
          rw [Int.natAbs_mul, Nat.mul_comm 4]
          exact Nat.mul_le_mul (hcE m) (tern4_bound _ (hm _ (List.getElem_mem hm'))))
        hmE
      have hstep : (tern4MgfHi hc.D 55 * tern4MgfHi hc.D (rmax + 55)) * S64 ≤ perUnit * (S64 * S64) :=
        mulHi_rat hS (Nat.le_refl _) (Nat.le_refl _)
      have hpow := fpPowHi_sound hS hstep 11 (hc.k * 256) hk256
      have hrat : (tern4MgfHi hc.D (rmax + 55) ^ (hc.k * 256) * tern4MgfHi hc.D 55 ^ (hc.k * 256)) * S64 ≤
          mgfTot * (S64 ^ (hc.k * 256) * S64 ^ (hc.k * 256)) := by
        rw [Nat.mul_comm (tern4MgfHi hc.D (rmax + 55) ^ _), ← Nat.mul_pow, ← Nat.mul_pow]
        exact hpow
      have hcomp := hpair.of_rat (Nat.mul_pos (Nat.pow_pos hS) (Nat.pow_pos hS)) hrat
      unfold MgfBound at hcomp ⊢
      refine (sumOver_congr fun ω _ => ?_) ▸ hcomp
      congr 1
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte, fCoord, cZ, cE]
        have e1 : linComb (hc.k * 256) (fun m => -dotCoeff ec h m) ω.1 = -linComb (hc.k * 256) (dotCoeff ec h) ω.1 :=
          (linComb_neg (hc.k * 256) (dotCoeff ec h) ω.1).symm
        have e2 : linComb (hc.k * 256) (fun m => -dotCoeff c.r h m) ω.2 = -linComb (hc.k * 256) (dotCoeff c.r h) ω.2 :=
          (linComb_neg (hc.k * 256) (dotCoeff c.r h) ω.2).symm
        change linComb (hc.k * 256) (dotCoeff ec h) ω.1 +
          linComb (hc.k * 256) (fun m => -dotCoeff c.r h m) ω.2 = _
        rw [e1, e2]; omega
      · simp only [↓reduceIte, fCoord, cZ, cE]
    let Btot := (hc.k * 256) * (4 * (rmax + 55)) + (hc.k * 256) * (4 * 55)
    have hbd : ∀ ω ∈ regKeySpace hc.k, (fCoord h ω).natAbs ≤ Btot := by
      intro ω hω
      obtain ⟨hz, hep⟩ := mem_pairSpace.mp hω
      have h1 := linComb_natAbs_le (hc.k * 256) (4 * (rmax + 55)) (fun m => -dotCoeff ec h m) ω.1 fun m => by
        obtain ⟨hl, hm⟩ := mem_seqs hz; have hm' : m.val < ω.1.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some]
        rw [Int.natAbs_mul, Int.natAbs_neg, Nat.mul_comm 4]
        exact Nat.mul_le_mul (dotCoeff_natAbs_le hec_bd h m) (tern4_bound _ (hm _ (List.getElem_mem hm')))
      have h2 := linComb_natAbs_le (hc.k * 256) (4 * 55) (dotCoeff c.r h) ω.2 fun m => by
        obtain ⟨hl, hm⟩ := mem_seqs hep; have hm' : m.val < ω.2.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some]
        rw [Int.natAbs_mul, Nat.mul_comm 4]
        exact Nat.mul_le_mul (dotCoeff_natAbs_le hbm.1 h m) (tern4_bound _ (hm _ (List.getElem_mem hm')))
      unfold fCoord Btot; omega
    by_cases hτB : rem + 1 ≤ Btot
    · have hcert : 2 * 2 ^ hc.coordBits * mgfTot ≤ fpPowLo S64 (((hc.D + 1) * S64) / hc.D) 25 (rem + 1) := by
        have hco := hv.2.2.2
        unfold mgfTot perUnit rem
        rw [hrmax_eq, hthr_hc]
        exact hco
      have hpos_m : MgfBound (hc.D + 1) hc.D Btot (regKeySpace hc.k) (fCoord h) mgfTot S64 := hmgf_sgn true
      have hneg_m : MgfBound (hc.D + 1) hc.D Btot (regKeySpace hc.k) (fun ω => -fCoord h ω) mgfTot S64 := hmgf_sgn false
      exact MgfBound.tail_of_fp hD hQP hS hτB hrem25 hbd hpos_m hneg_m hcert
    · have hzero : (regKeySpace hc.k).countP (fun ω => decide (rem + 1 ≤ (fCoord h ω).natAbs)) = 0 := by
        rw [List.countP_eq_zero]
        intro ω hω; have := hbd ω hω; simp only [decide_eq_true_eq]; omega
      rw [hzero, Nat.zero_mul]; exact Nat.zero_le _
  -- Connect `!margin` directly to `∃ h ∈ activeCoords s, rem + 1 ≤ |fCoord h ω|` via `margin_of_decomp`!
  let events : List ((List Int × List Int) → Bool) :=
    (activeCoords s).map fun h => fun ω => decide (rem + 1 ≤ (fCoord h ω).natAbs)
  have hsub : (regKeySpace hc.k).countP (fun ω => !margin (setupWithRegKey s i ω) c i (vecOfList hc.k ω.1) a) ≤
      (regKeySpace hc.k).countP (fun ω => events.any (· ω)) := by
    apply countP_mono
    intro ω hω hbad
    rw [Bool.not_eq_true'] at hbad
    rw [List.any_eq_true]
    have hnot : ¬ ∀ h ∈ activeCoords s, (fCoord h ω).natAbs ≤ rem := by
      intro hall
      have hm_ok : margin (setupWithRegKey s i ω) c i (vecOfList hc.k ω.1) a = true := by
        apply margin_of_decomp (setupWithRegKey s i ω) c i (vecOfList hc.k ω.1) a ship
        intro h hh
        have hfh := hall h hh
        have hfl := hbm.2.2 h
        -- Show `decompNoise (setupWithRegKey s i ω) c.r c.e (c1Round ...) (c.flood i h) i z h = fCoord h ω + c.flood i h`!
        have heq_ep : err (setupWithRegKey s i ω).q ((setupWithRegKey s i ω).publicKey i)
            (mv (tr (setupWithRegKey s i ω).matrix) (vecOfList hc.k ω.1)) = vecOfList hc.k ω.2 := by
          funext j l
          obtain ⟨_, hep⟩ := mem_pairSpace.mp hω
          obtain ⟨hlep, hmep⟩ := mem_seqs hep
          have hq : 17 ≤ s.q := by have := s.large; unfold Setup.q; omega
          have hidx : j.val * 256 + l.val < hc.k * 256 := by
            have h1 : (j.val + 1) * 256 ≤ hc.k * 256 := Nat.mul_le_mul_right 256 j.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left l.isLt (j.val * 256)) h1
          have hi : j.val * 256 + l.val < ω.2.length := Nat.lt_of_lt_of_eq hidx hlep.symm
          have hepb : (vecOfList hc.k ω.2 j l).natAbs ≤ 4 := by
            unfold vecOfList
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            exact tern4_bound _ (hmep _ (List.getElem_mem hi))
          have hq_eq : (setupWithRegKey s i ω).q = s.q := rfl
          rw [hq_eq]
          simp only [err, setupWithRegKey, ↓reduceIte]
          have hsub' : mv (tr s.matrix) (vecOfList hc.k ω.1) j l + vecOfList hc.k ω.2 j l -
              mv (tr s.matrix) (vecOfList hc.k ω.1) j l = vecOfList hc.k ω.2 j l := by omega
          rw [hsub', center_small (q := s.q) (y := vecOfList hc.k ω.2 j l) rfl (by omega) (by omega)]
        have hdot_add : dot c.e (vecOfList hc.k ω.1) h + dot (c1Round s c) (vecOfList hc.k ω.1) h =
            dot ec (vecOfList hc.k ω.1) h := by
          have hsum : ∀ (m : Nat) (f g : Fin m → Int),
              (List.ofFn f).sum + (List.ofFn g).sum = (List.ofFn fun idx => f idx + g idx).sum := by
            intro m f g
            induction m with
            | zero => rfl
            | succ m ih =>
              rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.sum_cons, List.sum_cons,
                List.sum_cons, ← ih (fun idx => f idx.succ) (fun idx => g idx.succ)]; omega
          unfold dot ec
          rw [hsum]
          apply congrArg List.sum; apply List.ext_getElem
          · rw [List.length_ofFn, List.length_ofFn]
          · intro j hj _
            rw [List.length_ofFn] at hj
            simp only [List.getElem_ofFn, hsum]
            apply congrArg List.sum; apply List.ext_getElem
            · rw [List.length_ofFn, List.length_ofFn]
            · intro l hl _
              rw [List.length_ofFn] at hl
              simp only [List.getElem_ofFn, Int.add_mul]
        have hdn : decompNoise (setupWithRegKey s i ω) c.r c.e (c1Round (setupWithRegKey s i ω) c)
            (c.flood i h) i (vecOfList hc.k ω.1) h = fCoord h ω + c.flood i h := by
          unfold decompNoise fCoord
          rw [heq_ep]
          have hc1eq : c1Round (setupWithRegKey s i ω) c = c1Round s c := rfl
          rw [hc1eq, dot_vecOfList_eq_linComb ω.2 c.r h, ← linComb_neg (hc.k * 256) (dotCoeff ec h) ω.1,
            ← dot_left_vecOfList_eq_linComb ec ω.1 h, ← hdot_add]
          omega
        have hthr_reg : thresh (setupWithRegKey s i ω) = thresh s := rfl
        rw [hdn, hthr_reg]; unfold rem at hfh; omega
      rw [hm_ok] at hbad; cases hbad
    have ⟨h, hh, hgt⟩ : ∃ h ∈ activeCoords s, ¬ (fCoord h ω).natAbs ≤ rem :=
      Classical.byContradiction fun hc' => hnot fun h hh => Classical.byContradiction fun hn => hc' ⟨h, hh, hn⟩
    exact ⟨fun ω' => decide (rem + 1 ≤ (fCoord h ω').natAbs),
      List.mem_map.mpr ⟨h, hh, rfl⟩, decide_eq_true (by omega)⟩
  have hunion := countP_any_uniform_le (l := regKeySpace hc.k) (bs := events) (N := 1) (D := 2 ^ hc.coordBits)
    fun b hb => by
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hb
      simpa only [Nat.one_mul] using hcoord h hh
  have hlen : events.length = (activeCoords s).length := by simp [events]
  rw [hlen, Nat.mul_one] at hunion
  exact Nat.le_trans (Nat.mul_le_mul_right _ hsub) hunion

theorem boxMullerRange_example : BoxMullerRange (Example.sample 1) 0 636102 :=
  ⟨fun _ _ => by simp [Example.sample], fun _ _ => by simp [Example.sample], fun _ => by simp [Example.sample]⟩

/-- Construct a `Block` and its registered key roster from `n` independent `Setup::register`
4-ternary seat draws `draws ∈ seqs (regKeySpace k) n`. -/
def keysOfRegDraws (k : Nat) (draws : List (List Int × List Int)) (i : Nat) : Vec k :=
  vecOfList k (draws.getD i ([], [])).1

def setupOfRegDraws (s : Setup k w) (draws : List (List Int × List Int)) : Setup k w :=
  { s with
    publicKey := fun i a l =>
      mv (tr s.matrix) (vecOfList k (draws.getD i ([], [])).1) a l +
        vecOfList k (draws.getD i ([], [])).2 a l }

def blockOfRegDraws {d : Nat} (B : Block n t k w d) (draws : List (List Int × List Int)) : Block n t k w d :=
  { B with setup := setupOfRegDraws B.setup draws }

/-- Exact equivalence between the decidable per-seat margin check and `Block.GoodForKeys` on
`blockOfRegDraws B draws` (the exact same predicate used by `Block.openK_of_goodForKeys` and
`Block.goodForKeysCipher_recovers`). -/
theorem blockOfRegDraws_goodForKeys_iff {d : Nat} (B : Block n t k w d)
    (draws : List (List Int × List Int)) (τ : Tape w d) :
    ((List.range n).all fun i =>
      margin (blockOfRegDraws B draws).setup ((blockOfRegDraws B draws).coins τ) i
        (keysOfRegDraws k draws i) ((blockOfRegDraws B draws).shares τ i)) = true ↔
    (blockOfRegDraws B draws).GoodForKeys (keysOfRegDraws k draws) τ := by
  rw [List.all_eq_true]
  constructor
  · intro h i hi; exact h i (List.mem_range.mpr hi)
  · intro h i hi; exact h i (List.mem_range.mp hi)

/-- **Exact bridge on `Block.GoodForKeys`**: across all `n` seats drawn from `Setup::register`
4-ternary keys (`seqs (regKeySpace hc.k) n`), for ANY tape `τ` whose coins lie in `cipher.rs`'s
deterministic 52-bit Box–Muller support (`BoxMullerRange`), the fraction of rosters for which
`Block.GoodForKeys` FAILS (excluding `τ` from `Block.goodForKeysCipher` / `Block.openK_of_goodForKeys`)
is at most `n * (activeCoords B.setup).length / 2 ^ hc.coordBits` (`≤ 2⁻³⁷⁷`..`2⁻⁴⁰⁶` for rank-5
`RomCompact`, `≤ 2⁻²¹⁷`..`2⁻²²²` for rank-5 `direct/Rom48`), with ZERO rounding heuristic. -/
theorem slot_honest_block_goodForKeys_failure_le {d : Nat} (hc : HonestRegCert) (hmem : hc ∈ honestRegCerts)
    (B : Block n t hc.k w d) (τ : Tape w d)
    (ship : Shipped B.setup) (hM : B.setup.M = hc.M) (hdu : B.setup.du = hc.du)
    (hmode : isCompact B.setup.mode = hc.compact)
    (hbm : ∀ i < n, BoxMullerRange (B.coins τ) i hc.floodMax) :
    (seqs (regKeySpace hc.k) n).countP
      (fun draws => !((List.range n).all fun i =>
        margin (blockOfRegDraws B draws).setup ((blockOfRegDraws B draws).coins τ) i
          (keysOfRegDraws hc.k draws i) ((blockOfRegDraws B draws).shares τ i))) * 2 ^ hc.coordBits ≤
      n * (activeCoords B.setup).length * (seqs (regKeySpace hc.k) n).length := by
  let d0 : List Int × List Int := ([], [])
  let seatBad (i : Nat) (ω : List Int × List Int) : Bool :=
    !margin (setupWithRegKey B.setup i ω) (B.coins τ) i (vecOfList hc.k ω.1) (B.shares τ i)
  have hmargin_eq : ∀ (draws : List (List Int × List Int)) (i : Nat),
      margin (blockOfRegDraws B draws).setup ((blockOfRegDraws B draws).coins τ) i
        (keysOfRegDraws hc.k draws i) ((blockOfRegDraws B draws).shares τ i) =
      margin (setupWithRegKey B.setup i (draws.getD i d0)) (B.coins τ) i
        (vecOfList hc.k (draws.getD i d0).1) (B.shares τ i) := by
    intro draws i
    have hpk : (blockOfRegDraws B draws).setup.publicKey i =
        (setupWithRegKey B.setup i (draws.getD i d0)).publicKey i := by
      funext a l; simp [blockOfRegDraws, setupOfRegDraws, setupWithRegKey, d0]
    have hsh : (blockOfRegDraws B draws).shares τ i = B.shares τ i := rfl
    unfold margin sender
    rw [hpk, hsh]; rfl
  let events : List (List (List Int × List Int) → Bool) :=
    (List.range n).map fun i => fun draws => seatBad i (draws.getD i d0)
  have hsub : (seqs (regKeySpace hc.k) n).countP
      (fun draws => !((List.range n).all fun i =>
        margin (blockOfRegDraws B draws).setup ((blockOfRegDraws B draws).coins τ) i
          (keysOfRegDraws hc.k draws i) ((blockOfRegDraws B draws).shares τ i))) ≤
      (seqs (regKeySpace hc.k) n).countP (fun draws => events.any (· draws)) := by
    apply countP_mono
    intro draws _ hbad
    rw [Bool.not_eq_true'] at hbad
    rw [List.any_eq_true]
    have hnot : ¬ ((List.range n).all fun i =>
        margin (blockOfRegDraws B draws).setup ((blockOfRegDraws B draws).coins τ) i
          (keysOfRegDraws hc.k draws i) ((blockOfRegDraws B draws).shares τ i)) = true := by
      rw [hbad]; decide
    rw [List.all_eq_true] at hnot
    have ⟨i, hi, hni⟩ : ∃ i ∈ List.range n,
        ¬ margin (blockOfRegDraws B draws).setup ((blockOfRegDraws B draws).coins τ) i
          (keysOfRegDraws hc.k draws i) ((blockOfRegDraws B draws).shares τ i) = true :=
      Classical.byContradiction fun hc' => hnot fun i hi => Classical.byContradiction fun hn => hc' ⟨i, hi, hn⟩
    refine ⟨fun ds => seatBad i (ds.getD i d0), List.mem_map.mpr ⟨i, hi, rfl⟩, ?_⟩
    dsimp only [seatBad]
    rw [← hmargin_eq draws i]
    cases hm : margin (blockOfRegDraws B draws).setup ((blockOfRegDraws B draws).coins τ) i
        (keysOfRegDraws hc.k draws i) ((blockOfRegDraws B draws).shares τ i)
    · rfl
    · exact absurd hm hni
  have hpos : 0 < (regKeySpace hc.k).length := by
    unfold regKeySpace tern4
    rw [length_pairSpace, length_seqs, List.length_map, length_seqs]
    have h3 : tern1.length = 3 := rfl
    rw [h3]
    exact Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide))) (Nat.pow_pos (Nat.pow_pos (by decide)))
  have hunion := countP_any_uniform_le (l := seqs (regKeySpace hc.k) n) (bs := events)
    (N := (activeCoords B.setup).length) (D := 2 ^ hc.coordBits) fun b hb => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      have hi' : i < n := List.mem_range.mp hi
      have hcoord := countP_seqs_coord (regKeySpace hc.k) (seatBad i) d0 hi'
      have hseat := slot_honest_reg_actual_margin_failure_le hc hmem B.setup (B.coins τ) i
        (B.shares τ i) ship hM hdu hmode (hbm i hi')
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc (seqs (regKeySpace hc.k) n).countP (fun ds => seatBad i (ds.getD i d0)) *
            2 ^ hc.coordBits * (regKeySpace hc.k).length
          = (seqs (regKeySpace hc.k) n).countP (fun ds => seatBad i (ds.getD i d0)) *
            (regKeySpace hc.k).length * 2 ^ hc.coordBits := by ac_rfl
        _ = (regKeySpace hc.k).countP (seatBad i) * 2 ^ hc.coordBits *
            (seqs (regKeySpace hc.k) n).length := by rw [hcoord]; ac_rfl
        _ ≤ ((activeCoords B.setup).length * (regKeySpace hc.k).length) *
            (seqs (regKeySpace hc.k) n).length := Nat.mul_le_mul_right _ hseat
        _ = (activeCoords B.setup).length * (seqs (regKeySpace hc.k) n).length *
            (regKeySpace hc.k).length := by ac_rfl
  have hlen : events.length = n := by unfold events; rw [List.length_map, List.length_range]
  rw [hlen] at hunion
  exact Nat.le_trans (Nat.mul_le_mul_right _ hsub) hunion

#assert_std_axioms c1_round_bound roundErr_inj sumOver_roundErr_le roundErr_mgf_of_fp
  margin_of_decomp dot_vecOfList_eq_linComb dot_left_vecOfList_eq_linComb
  blockDrawGood_implies_margin slot_coord_failure_of_cert slot_block_failure_of_cert
  shippedCerts_all_valid slot_shipped_failure_le slot_shipped_rademacher_failure_le
  slot_k5_n128_compact_failure_le slot_k5_n2048_compact_failure_le slot_k5_n2048_direct_failure_le
  tern1_symm tern4_symm tern4_bound tern4_mgf_of_fp setupWithRegKey_authentic
  honestRegCerts_all_valid slot_honest_reg_actual_margin_failure_le boxMullerRange_example
  blockOfRegDraws_goodForKeys_iff slot_honest_block_goodForKeys_failure_le
end WrapTail

#assert_std_axioms layout pack_bits body_reads decode_bit unpack_chunks unwrap_wrap
end PanZk.Zkvm.SlotEncryption.Wraps
