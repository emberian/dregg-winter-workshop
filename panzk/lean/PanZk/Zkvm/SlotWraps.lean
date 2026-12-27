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
  · rename_i e; simp only [e, ite_true]
  · rename_i e
    simp only [e, ite_false]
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

#assert_std_axioms reads reconstruct_header recovers_of_margin recovers opens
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

theorem light : ShortCoins setup (sample 1) 0 := by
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

theorem direct_margin (a : Row 1) : margin setup (sample 1) 0 (fun _ _ => 0) a = true :=
  margin_of_short _ _ _ _ _ (by unfold Shipped; exact ⟨.inl rfl, .inl ⟨rfl,rfl⟩, by decide⟩) clean light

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

#assert_std_axioms clean light direct_margin tooth_large_flood
end Example
#assert_std_axioms layout pack_bits body_reads decode_bit unpack_chunks unwrap_wrap
end PanZk.Zkvm.SlotEncryption.Wraps
