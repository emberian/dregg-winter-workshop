-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SlotRecovery
import PanZk.Bushel.SuccinctOpening
import PanZk.WitnessedCall.RecordPoly
import Dsig.Crypto.SmallWoodField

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

theorem recovers
    (bound : ∀ τ i z, i < n → authentic B.setup i z = true →
      margin B.setup (B.coins τ) i z (B.shares τ i) = true) :
    Recovers B.cipher := by
  intro rs τ m len good
  obtain ⟨_, valid⟩ := of_decide_eq_true good
  exact congrArg some (B.reconstruct_header τ rs len good
    fun r hr => bound τ _ _ (valid r hr).1 (valid r hr).2)

theorem opens [DecidableEq (Header k w × Bytes)]
    (bound : ∀ τ i z, i < n → authentic B.setup i z = true →
      margin B.setup (B.coins τ) i z (B.shares τ i) = true)
    {rs : List (Release k)} (len : rs.length = t) (good : B.cipher.valid rs = true)
    (τ : Tape w d) (m : Bytes) :
    B.cipher.openK rs (B.cipher.encrypt τ m) = some (τ, m) :=
  openK_seal (B.recovers bound) B.reads len good

#assert_std_axioms reads reconstruct_header recovers opens
end Block
#assert_std_axioms layout pack_bits body_reads decode_bit unpack_chunks unwrap_wrap
end PanZk.Zkvm.SlotEncryption.Wraps
