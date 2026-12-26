import PanZk.Passkey.StandardVc
import Dsig.Tooth

/-!
# What the credential circuit establishes

`core_sound`: on a trace whose first words are the public words of a statement `s`
(`Stmt.regions`), the constraints of `core z` give `Holds z s e x y`: the documents, digests, places,
numbers, keys and outputs described in `PanZk.Passkey.StandardVc`, read off the trace as byte strings.

`Filled h F f g L` says that `f` is the padded text of the form `F` with fillers of the lengths `g`: its literal bytes, fillers no
longer than they may be, and strings that do not end early. `filledText` is the text without the fillers, which is
what the issuer signed. What such a text says is `PanZk.Passkey.StandardVcMeaning`.
-/

namespace PanZk.Passkey.StandardVc

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Emit.RealCrypto (shaH0)
open PanZk.Passkey.Sha256Slab (u wd u_ofNat u_bit andRow_eq)
open PanZk.Passkey.Sha256Words
open PanZk.Passkey.Sha256Chain (h0L)
open PanZk.Passkey.VcGadgets
open PanZk.Authmesh.UniformBlindVc
open PanZk.Pool.PoolSpend (hash32Lo)
open PanZk.Pool.CoReceiptFill (busPortLinkTag turboShake1Block32_eq_hash32Lo)

set_option autoImplicit false

/-! ## Byte strings of a trace -/

/-- The first `n` bytes of a stream. -/
def take (f : Nat → UInt8) (n : Nat) : List UInt8 := (List.range n).map f

theorem length_take (f : Nat → UInt8) (n : Nat) : (take f n).length = n := by simp [take]

theorem take_getD (f : Nat → UInt8) (n p : Nat) (hp : p < n) : (take f n).getD p 0 = f p := by
  simp [take, List.getD_eq_getElem?_getD, hp]

theorem take_congr {f g : Nat → UInt8} {n : Nat} (h : ∀ p, p < n → f p = g p) : take f n = take g n :=
  List.map_congr_left fun p hp => h p (List.mem_range.1 hp)

theorem take_add (f : Nat → UInt8) (m n : Nat) : take f (m + n) = take f m ++ take (fun p => f (m + p)) n := by
  simp [take, List.range_add, List.map_append, List.map_map, Function.comp_def]

theorem stream_eq_take (w : Nat → BitVec 64) (b m : Nat) :
    stream (fun j => u (w (b + j))) m = take (B w (at' b m)) (4 * m) := by
  apply list_ext_getD
  · rw [length_stream, length_take]
  · intro p hp
    rw [length_stream] at hp
    rw [stream_getD _ _ _ hp, take_getD _ _ _ hp, B_at' _ _ _ _ hp]

theorem take_take (f : Nat → UInt8) (n L : Nat) (h : L ≤ n) : (take f n).take L = take f L := by
  rw [show n = L + (n - L) by omega, take_add, List.take_left' (length_take _ _)]

/-! ## base64url of a whole string -/

theorem base64url_group {a b c : UInt8} {r : List UInt8} :
    base64url (a :: b :: c :: r) = base64url [a, b, c] ++ base64url r := by
  rw [base64url, base64url, base64url]; rfl

/-- Groups of four characters that encode groups of three bytes are the encoding of the first `L`
bytes, when the rest are zero. -/
theorem base64url_groups : ∀ (n L : Nat) (c b : Nat → UInt8), L ≤ 3 * n →
    (∀ p, L ≤ p → p < 3 * n → b p = 0) →
    (∀ j, j < n → [c (4 * j), c (4 * j + 1), c (4 * j + 2), c (4 * j + 3)] =
      base64url [b (3 * j), b (3 * j + 1), b (3 * j + 2)]) →
    base64url (take b L) = take c ((4 * L + 2) / 3)
  | n, 0, c, b, _, _, _ => rfl
  | 0, L + 1, _, _, h, _, _ => by omega
  | n + 1, 1, c, b, _, hz, hg => by
    have g := hg 0 (by omega)
    simp only [Nat.mul_zero, Nat.zero_add, hz 1 (by omega) (by omega), hz 2 (by omega) (by omega)] at g
    simp only [base64url, UInt8.toNat_zero, Nat.add_zero, List.cons_append, List.nil_append,
      List.cons.injEq, and_true] at g
    show base64url [b 0] = [c 0, c 1]
    simp only [base64url, List.cons.injEq, and_true]
    rw [g.1, g.2.1]
    have := (b 0).toNat_lt
    constructor <;> (congr 1; omega)
  | n + 1, 2, c, b, _, hz, hg => by
    have g := hg 0 (by omega)
    simp only [Nat.mul_zero, Nat.zero_add, hz 2 (by omega) (by omega)] at g
    simp only [base64url, UInt8.toNat_zero, Nat.add_zero, List.cons_append, List.nil_append,
      List.cons.injEq, and_true] at g
    show base64url [b 0, b 1] = [c 0, c 1, c 2]
    simp only [base64url, List.cons.injEq, and_true]
    rw [g.1, g.2.1, g.2.2.1]
    have := (b 0).toNat_lt
    have := (b 1).toNat_lt
    refine ⟨?_, ?_, ?_⟩ <;> (congr 1; omega)
  | n + 1, L + 3, c, b, h, hz, hg => by
    have ih := base64url_groups n L (fun p => c (4 + p)) (fun p => b (3 + p)) (by omega)
      (fun p h1 h2 => hz _ (by omega) (by omega)) fun j hj => by
        have := hg (j + 1) (by omega)
        simp only [show 4 + 4 * j = 4 * (j + 1) by omega, show 4 + (4 * j + 1) = 4 * (j + 1) + 1 by omega,
          show 4 + (4 * j + 2) = 4 * (j + 1) + 2 by omega, show 4 + (4 * j + 3) = 4 * (j + 1) + 3 by omega,
          show 3 + 3 * j = 3 * (j + 1) by omega, show 3 + (3 * j + 1) = 3 * (j + 1) + 1 by omega,
          show 3 + (3 * j + 2) = 3 * (j + 1) + 2 by omega]
        exact this
    rw [show L + 3 = 3 + L by omega, take_add, show (4 * (3 + L) + 2) / 3 = 4 + (4 * L + 2) / 3 by omega, take_add]
    have e : take b 3 = [b 0, b 1, b 2] := rfl
    rw [e, List.cons_append, List.cons_append, List.cons_append, List.nil_append, base64url_group, ih]
    have g := hg 0 (by omega)
    simp only [Nat.mul_zero, Nat.zero_add] at g
    rw [← g]; rfl

/-! ## Public words -/

theorem packBytes_byte (f : Nat → UInt8) (p : Nat) : beByte (u (packBytes f (p / 4))) (p % 4) = f p := by
  have h0 := (f (4 * (p / 4))).toNat_lt; have h1 := (f (4 * (p / 4) + 1)).toNat_lt
  have h2 := (f (4 * (p / 4) + 2)).toNat_lt; have h3 := (f (4 * (p / 4) + 3)).toNat_lt
  have hu : (u (packBytes f (p / 4))).toNat = (((f (4 * (p / 4))).toNat * 256 + (f (4 * (p / 4) + 1)).toNat) * 256 +
      (f (4 * (p / 4) + 2)).toNat) * 256 + (f (4 * (p / 4) + 3)).toNat := by
    show ((packBytes f (p / 4)).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth, packBytes, BitVec.toNat_ofNat]; omega
  have hp : p = 4 * (p / 4) + p % 4 := by omega
  have hk : p % 4 < 4 := Nat.mod_lt _ (by decide)
  have goal : ∀ q, q < 4 → beByte (u (packBytes f (p / 4))) q = f (4 * (p / 4) + q) := by
    intro q hq
    obtain h | h | h | h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    all_goals
      subst h
      simp only [beByte, hu, Nat.add_zero]
      first
        | (rw [← UInt8.ofNat_toNat (x := f (4 * (p / 4)))]; congr 1; rw [UInt8.toNat_ofNat']; omega)
        | (rw [← UInt8.ofNat_toNat (x := f (4 * (p / 4) + 1))]; congr 1; rw [UInt8.toNat_ofNat']; omega)
        | (rw [← UInt8.ofNat_toNat (x := f (4 * (p / 4) + 2))]; congr 1; rw [UInt8.toNat_ofNat']; omega)
        | (rw [← UInt8.ofNat_toNat (x := f (4 * (p / 4) + 3))]; congr 1; rw [UInt8.toNat_ofNat']; omega)
  rw [goal _ hk, ← hp]

theorem packBytes_lt (f : Nat → UInt8) (j : Nat) : (packBytes f j).toNat < 2 ^ 32 := by
  have h0 := (f (4 * j)).toNat_lt; have h1 := (f (4 * j + 1)).toNat_lt
  have h2 := (f (4 * j + 2)).toNat_lt; have h3 := (f (4 * j + 3)).toNat_lt
  rw [packBytes, BitVec.toNat_ofNat]; omega

theorem bitsNat_lt (f : Nat → Bool) : ∀ n, bitsNat f n < 2 ^ n
  | 0 => by simp [bitsNat]
  | n + 1 => by
    have := bitsNat_lt f n
    have h2 : (f n).toNat ≤ 1 := by cases f n <;> decide
    have h3 : (f n).toNat * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ h2
    rw [bitsNat, Nat.pow_succ]; omega

theorem bitsNat_bit (f : Nat → Bool) : ∀ n i, (bitsNat f n).testBit i = (decide (i < n) && f i)
  | 0, i => by simp [bitsNat]
  | n + 1, i => by
    rw [bitsNat, Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ (bitsNat_lt f n), bitsNat_bit f n i]
    by_cases h : i < n
    · simp [h, show i < n + 1 by omega]
    · rw [ite_eq_right h]
      by_cases h2 : i = n
      · subst h2; cases f i <;> simp
      · rw [decide_eq_false (show ¬ i < n + 1 by omega)]
        have : i - n = (i - n - 1) + 1 := by omega
        rw [this]; cases f n <;> simp [Nat.testBit_succ]

/-- Words that hold a public set of places hold it. -/
theorem bitOf_pack {w : Nat → BitVec 64} {b m : Nat} {f : Nat → Bool} (h : ∀ j, j < m → w (b + j) = packBits f j)
    (p : Nat) : bitOf w (at' b m) p = (decide (p < 64 * m) && f p) := by
  by_cases hp : p < 64 * m
  · rw [bitOf, at'_val _ _ _ _ (by omega), h _ (by omega), packBits, BitVec.getLsbD_ofNat, bitsNat_bit,
      show 64 * (p / 64) + p % 64 = p by omega, decide_eq_true (Nat.mod_lt _ (by decide)), decide_eq_true hp]
    simp
  · rw [bitOf, show (at' b m).val w (p / 64) = 0#64 by simp [Src.val, at', show ¬ p / 64 < m by omega], decide_eq_false hp]
    simp

/-- The trace's words at a region are the region's. -/
def Pub (z : Size) (s : Stmt) (w : Nat → BitVec 64) : Prop :=
  ∀ i, i < pubCount z → w i = regionWord (s.regions z) i

theorem regionBase_lt : ∀ (l : List Nat) (k j n : Nat), l[k]? = some n → j < n → regionBase l k + j < l.sum
  | [], k, j, n, h, _ => by simp at h
  | m :: l, 0, j, n, h, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; simp only [regionBase, List.sum_cons]; omega
  | m :: l, k + 1, j, n, h, hj => by
    simp only [List.getElem?_cons_succ] at h
    have := regionBase_lt l k j n h hj
    simp only [regionBase, List.sum_cons]; omega

theorem Pub.region {z : Size} {s : Stmt} {w : Nat → BitVec 64} (h : Pub z s w) (k j : Nat) (r : Region)
    (hr : (s.regions z)[k]? = some r) (hj : j < r.1) : w (R z k + j) = r.2 j := by
  have hl : (lens z)[k]? = some r.1 := by rw [← regions_lens z s, List.getElem?_map, hr]; rfl
  rw [R, h _ (regionBase_lt _ k j _ hl hj)]
  exact regionWord_at _ k j r hr hj

theorem isMask_of {w : Nat → BitVec 64} {b m : Nat} {act : Nat → Bool}
    (h : ∀ j, j < m → w (b + j) = packMask act j) : IsMask w (at' b m) act m := by
  intro p hp
  rw [B_at' w b m p hp, h _ (by omega), packMask, packBytes_byte]

theorem isLit_of {w : Nat → BitVec 64} {b m : Nat} {l : Lits} (h : ∀ j, j < m → w (b + j) = packLits l j) :
    IsLit w (b + ·) l m := by
  intro p hp v hv
  have hk : p % 4 < 4 := Nat.mod_lt _ (by decide)
  have hw := h (p / 4) (by omega)
  have lo := packBytes_lt (fun p => (l p).getD 0) (p / 4)
  refine ⟨?_, fun i hi => ?_⟩
  · have e := packBytes_byte (fun p => (l p).getD 0) p
    simp only [hv, Option.getD_some] at e
    rw [← e]
    refine beByte_u_congr hk hk fun i hi => ?_
    show (w (b + p / 4)).getLsbD _ = _
    rw [hw, packLits, wbit, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, decide_eq_true (show 8 * (3 - p % 4) + i < 32 by omega)]
    simp
  · show (w (b + p / 4)).getLsbD _ = _
    rw [hw, packLits, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, decide_eq_true (show 32 + (8 * (3 - p % 4) + i) < 64 by omega),
      decide_eq_false (show ¬ 32 + (8 * (3 - p % 4) + i) < 32 by omega), Nat.add_sub_cancel_left]
    have e := packBytes_byte (fun p => if (l p).isSome then 255 else 0) p
    simp only [hv, Option.isSome_some, ↓reduceIte] at e
    have hb := beByte_u_bit (packBytes (fun p => if (l p).isSome then 255 else 0) (p / 4)) (p % 4) i hk hi
    rw [e, wbit] at hb
    rw [← hb]
    have ff : (255 : UInt8).toBitVec.getLsbD i = true := by
      obtain h | h | h | h | h | h | h | h :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      all_goals (subst h; rfl)
    rw [ff]; simp

theorem mask43_lin (w : Nat → BitVec 64) : IsMaskLin w mask43 (fun p => decide (p < 43)) 11 := by
  intro p _ i hi
  have hk : p % 4 < 4 := Nat.mod_lt _ (by decide)
  have e := packBytes_byte (fun p => if decide (p < 43) then 255 else 0) p
  show wbit ((SlabLin.const (packMask _ (p / 4))).eval w) (p % 4) i = _
  rw [eval_const, packMask, ← beByte_u_bit _ _ _ hk hi, e]
  have ff : (255 : UInt8).toBitVec.getLsbD i = true := by
    obtain h | h | h | h | h | h | h | h :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals (subst h; rfl)
  by_cases hp : p < 43
  · simp only [hp, decide_true, ↓reduceIte]; exact ff
  · simp [hp]

/-! ## What is written where -/

/-- The text a document is signed or hashed as. -/
def encode (b64 : Bool) (doc : List UInt8) : List UInt8 := if b64 then base64url doc else doc

/-- Characters of the text of an `L`-byte document. -/
def textLen (b64 : Bool) (L : Nat) : Nat := if b64 then (4 * L + 2) / 3 else L

/-- Thirty-two bytes are written at a place: in base64url, forty-three characters, or as they are. -/
def Written (b64 : Bool) (v : List UInt8) (text : Nat → UInt8) : Prop :=
  encode b64 v = take text (if b64 then 43 else 32)

/-- The public mask check in `standard_vc.rs` counts active positions in the twenty-byte
window. Inactive bytes, including separators in dates, contribute no decimal place. -/
def Num.active (n : Num) : Nat := (List.range 20).countP n.act

theorem digits_lt_pow (act : Nat → Bool) (f : Nat → UInt8) (k : Nat)
    (valid : ∀ p, p < k → act p = true → 48 ≤ (f p).toNat ∧ (f p).toNat ≤ 57) :
    digits act f k < 10 ^ (List.range k).countP act := by
  induction k with
  | zero => simp [digits]
  | succ k ih =>
    have prev := ih fun p hp => valid p (by omega)
    rw [digits, List.range_succ, List.countP_append, List.countP_singleton]
    cases ha : act k with
    | false => simpa using prev
    | true =>
      have hi := (valid k (by omega) ha).2
      simp only [ite_true, Nat.pow_succ]
      omega

/-- A number read from a document is exactly its decimal value and lies in its range. -/
def NumHolds (n : Num) (doc : Nat → UInt8) (v : BitVec 64) : Prop :=
  (∀ p, p < 20 → n.act p = true → 48 ≤ (doc (n.off + p)).toNat ∧ (doc (n.off + p)).toNat ≤ 57) ∧
  v.toNat = digits n.act (fun p => doc (n.off + p)) 20 ∧ n.lo ≤ v.toNat ∧ v.toNat ≤ n.hi

theorem NumHolds.decimal_bounds {n : Num} {doc : Nat → UInt8} {v : BitVec 64} (h : NumHolds n doc v) :
    n.lo ≤ digits n.act (fun p => doc (n.off + p)) 20 ∧ digits n.act (fun p => doc (n.off + p)) 20 ≤ n.hi := by
  rw [← h.2.1]
  exact h.2.2

/-- Twenty nines would pass a range check on the residue alone. -/
#tooth tooth_decimal_wrap :
    let n : Num := ⟨0, fun _ => true, 7766279631452241919, 7766279631452241919⟩
    let doc : Nat → UInt8 := fun _ => 57
    n.active > 19 ∧ digits n.act doc 20 % 2 ^ 64 = n.hi ∧
      ¬NumHolds n doc (BitVec.ofNat 64 n.hi) := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  exact absurd h.2.1 (by decide)

/-! ## The gadgets of the circuit -/

section
variable {T : Tables} {w : Nat → BitVec 64}

/-- The first thirty-two bytes of a stream. -/
def key (w : Nat → BitVec 64) (X : Src) : List UInt8 := take (B w X) 32

theorem field_sound (z : Size) (J : Src) (o : Nat) (hT : T[0]? = some (byteTable b64Val))
    (off : Nat) (ho : w o = BitVec.ofNat 64 off) (hoff : off < 2 ^ offBits) :
    Sound T w (field z J o) fun D => Written z.b64 (key w D) (fun p => B w J (off + p)) := by
  have hov : (w o).toNat % 2 ^ offBits = off := by
    have : (2 : Nat) ^ offBits < 2 ^ 64 := by decide
    rw [ho, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hoff this), Nat.mod_eq_of_lt hoff]
  unfold field
  cases hb : z.b64 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine (window_sound o 8 offBits J (by decide)).weaken fun D hD => ?_
    simp only [Written, encode, Bool.false_eq_true, ↓reduceIte, key]
    refine take_congr fun p hp => ?_
    rw [hD p (by omega), hov, Nat.add_comm]
  | true =>
    simp only [↓reduceIte]
    refine (window_sound o 11 offBits J (by decide)).bind fun V hV => ?_
    refine (gate_sound V mask43 65 11 _ (mask43_lin w)).bind fun C hC => ?_
    refine (b64Dec_sound C 11 hT).bind fun D hD => ?_
    refine (emit_sound _).bind fun _ h0 => Sound.pure ?_
    have hz : ∀ i, i < 32 → (D.val w 8).getLsbD i = false := fun i hi => by
      have := congrArg (fun z => BitVec.getLsbD z i) (andRow_eq (h0 _ (List.mem_singleton_self _)))
      simpa only [eval_zero, eval_src_id, BitVec.getLsbD_and, BitVec.getLsbD_zero, ones32_bit w i hi, Bool.and_true] using this.symm
    have g := base64url_groups 11 32 (B w C) (B w D) (by omega) (fun p h1 h2 => by
      have : p / 4 = 8 := by omega
      rw [B, this]
      exact beByte_u_eq (Nat.mod_lt _ (by decide)) fun i hi => by rw [wbit, hz _ (by omega)]; simp) hD
    simp only [Written, encode, ↓reduceIte, key, g]
    refine take_congr fun p hp => ?_
    rw [hC p (by omega), ite_eq_left (by simp; omega), hV p (by omega), hov, Nat.add_comm]

theorem numIn_sound (X : Src) (r d bits : Nat) (n : Num) (hT : T[1]? = some (byteTable digVal))
    (hbits : bits ≤ 64) (hoff : n.off < 2 ^ bits) (hlo : n.lo < 2 ^ 64) (hhi : n.hi < 2 ^ 64) (cap : n.active ≤ 19)
    (hr : ∀ j, j < 3 → w (r + j) = numWords n j) (hd : ∀ j, j < 5 → w (d + j) = packMask n.act j) :
    Sound T w (numIn X r d bits) fun v => NumHolds n (B w X) (w v) := by
  have hov : (w r).toNat % 2 ^ bits = n.off := by
    have h0 := hr 0 (by decide)
    rw [Nat.add_zero] at h0
    have hp : (2 : Nat) ^ bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hbits
    rw [h0]
    simp only [numWords, ↓reduceIte, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hoff hp), Nat.mod_eq_of_lt hoff]
  refine (window_sound r 5 bits X hbits).bind fun V hV => ?_
  have hD : IsMask w (fun j => if j < 5 then some (d + j) else none) n.act 5 := isMask_of (b := d) hd
  refine (number_sound V (d + ·) 5 n.act hT hD).bind fun v hv => ?_
  refine (liftM_sound (assertLeW_sound w ⟨r + 1⟩ ⟨v⟩)).bind fun _ h1 => ?_
  refine (liftM_sound (assertLeW_sound w ⟨v⟩ ⟨r + 2⟩)).bind fun _ h2 => Sound.pure ?_
  have hVB : ∀ p, p < 20 → B w V p = B w X (n.off + p) := fun p hp => by rw [hV p (by omega), hov, Nat.add_comm]
  have w1 := hr 1 (by decide); have w2 := hr 2 (by decide)
  simp (decide := true) only [numWords, ↓reduceIte] at w1 w2
  simp only [WWord.val, w1, w2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt hhi] at h1 h2
  refine ⟨fun p hp ha => ?_, ?_, h1, h2⟩
  · rw [← hVB p hp]; exact hv.1 p (by omega) ha
  · have : ∀ k, k ≤ 20 → digits n.act (B w V) k = digits n.act (fun p => B w X (n.off + p)) k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro hk; simp only [digits, ih (by omega), hVB k (by omega)]
    have bound : digits n.act (B w V) 20 < 2 ^ 64 :=
      Nat.lt_trans (Nat.lt_of_lt_of_le (digits_lt_pow n.act (B w V) 20 hv.1)
        (Nat.pow_le_pow_right (by decide) (show (List.range 20).countP n.act ≤ 19 from cap))) (by decide)
    rw [hv.2, show 4 * 5 = 20 from rfl, Nat.mod_eq_of_lt bound, this 20 (Nat.le_refl _)]

/-! ## A text without its fillers -/

/-- `f` without the bytes `[s, s + g)` for each `(s, g)`, the last one taken out first. -/
def squeeze : List (Nat × Nat) → (Nat → UInt8) → Nat → UInt8
  | [], f => f
  | (s, g) :: r, f => dropAt s g (squeeze r f)

theorem squeeze_append : ∀ (a b : List (Nat × Nat)) (f : Nat → UInt8), squeeze (a ++ b) f = squeeze a (squeeze b f)
  | [], _, _ => rfl
  | (s, g) :: a, b, f => by simp only [List.cons_append, squeeze, squeeze_append a b f]

/-- The fillers of the first `v` values. -/
def Form.fillers (F : Form) (g : Nat → Nat) (v : Nat) : List (Nat × Nat) :=
  (List.range v).map fun u => ((F.gap u).start, g u)

theorem fillers_succ (F : Form) (g : Nat → Nat) (v : Nat) :
    F.fillers g (v + 1) = F.fillers g v ++ [((F.gap v).start, g v)] := by
  simp [Form.fillers, List.range_succ]

/-- `g 0 + .. + g (v - 1)`. -/
def sum (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | v + 1 => sum g v + g v

/-- What the verifier checks of a form and of the message around its text, once for a policy: the circuit has room, and the cells of
values of hidden lengths come one after the other. -/
structure FormOk (b64 : Bool) (h : Shape) (F : Form) (start a : Nat) (shift : Bool) : Prop where
  cap : F.len ≤ 4 * h.W
  count : (F.gapsFrom 0).length ≤ h.V
  most : ∀ v, v < h.V → (F.gap v).most < 2 ^ h.gb
  order : ∀ v, v + 1 < h.V → (F.gap v).start + (F.gap v).most ≤ (F.gap (v + 1)).start
  last : ∀ v, v + 1 = h.V → (F.gap v).start + (F.gap v).most ≤ F.len
  gb : h.gb ≤ 64
  r : h.r ≤ 64
  hstart : start < 64
  hshift : shift = false → start = 0
  room : 4 * h.nc b64 + 64 ≤ 64 * h.K ∨ shift = false ∧ 4 * h.nc b64 ≤ 64 * h.K
  hblocks : blocks (start + textLen b64 F.len) ≤ h.K
  bits : start + textLen b64 F.len < 2 ^ h.r
  big : 8 * (64 * a + (start + textLen b64 F.len)) < 2 ^ 19

/-- `f` is the padded text of `F` with fillers of the lengths `g`, for a document of `L` bytes. -/
structure Filled (h : Shape) (F : Form) (f : Nat → UInt8) (g : Nat → Nat) (L : Nat) : Prop where
  lit : ∀ (p : Nat) (c : UInt8), F.pads[p]? = some (.lit c) → f p = c
  most : ∀ v, v < h.V → g v ≤ (F.gap v).most
  fill : ∀ v, v < h.V → ∀ p, (F.gap v).start ≤ p → p < (F.gap v).start + g v → f p = 48
  strs : ∃ st, Strings (fun p => if F.strs p then f p else 48) F.strs (4 * h.W) st
  len : L + sum g h.V = F.len

/-- The text without its fillers. -/
def filledText (h : Shape) (F : Form) (f : Nat → UInt8) (g : Nat → Nat) (L : Nat) : List UInt8 :=
  take (squeeze (F.fillers g h.V) f) L

/-- The place after the first `v` cells of hidden values. -/
theorem sum_le {b64 : Bool} {h : Shape} {F : Form} {start a : Nat} {shift : Bool} (hok : FormOk b64 h F start a shift)
    (g : Nat → Nat) (hg : ∀ v, v < h.V → g v ≤ (F.gap v).most) :
    ∀ v, v < h.V → sum g (v + 1) ≤ (F.gap v).start + g v
  | 0, h0 => by simp [sum]
  | v + 1, hv => by
    have ih := sum_le hok g hg v (by omega)
    have := hok.order v hv; have := hg v (by omega)
    rw [sum]; omega

theorem sum_le_len {b64 : Bool} {h : Shape} {F : Form} {start a : Nat} {shift : Bool} (hok : FormOk b64 h F start a shift)
    (g : Nat → Nat) (hg : ∀ v, v < h.V → g v ≤ (F.gap v).most) : sum g h.V ≤ F.len := by
  cases hV : h.V with
  | zero => simp [sum]
  | succ v =>
    have := sum_le hok g hg v (by omega); have := hok.last v (by omega); have := hg v (by omega)
    omega

theorem dropAt_past (s g n : Nat) (f : Nat → UInt8) (h : ∀ p, n ≤ p → f p = 0) (hs : s + g ≤ n) :
    ∀ p, n - g ≤ p → dropAt s g f p = 0 := by
  intro p hp
  rw [dropAt, ite_eq_left (show s ≤ p by omega)]; exact h _ (by omega)

/-- A text that is zero from `n` on is zero from `n` less the fillers on without them. -/
theorem squeeze_past {b64 : Bool} {h : Shape} {F : Form} {start a : Nat} {shift : Bool} (hok : FormOk b64 h F start a shift)
    (g : Nat → Nat) (hg : ∀ v, v < h.V → g v ≤ (F.gap v).most) :
    ∀ (v n : Nat) (f : Nat → UInt8), v ≤ h.V → (∀ p, n ≤ p → f p = 0) → (∀ u, u + 1 = v → (F.gap u).start + g u ≤ n) →
      ∀ p, n - sum g v ≤ p → squeeze (F.fillers g v) f p = 0
  | 0, n, f, _, hf, _, p, hp => hf p (by simpa [sum] using hp)
  | v + 1, n, f, hv, hf, hn, p, hp => by
    have h1 := hn v rfl
    rw [fillers_succ, squeeze_append]
    refine squeeze_past hok g hg v (n - g v) _ (by omega) (dropAt_past _ _ n f hf h1) (fun u hu => ?_) p
      (by rw [sum] at hp; omega)
    subst hu
    have := hok.order u (by omega); have := hg u (by omega)
    omega

theorem textLen_mono (b64 : Bool) {m n : Nat} (h : m ≤ n) : textLen b64 m ≤ textLen b64 n := by
  cases b64 <;> simp only [textLen, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem getLsbD_andZero {x m : BitVec 64} (h : 0#64 = x &&& m) (i : Nat) (hm : m.getLsbD i = true) : x.getLsbD i = false := by
  have := congrArg (fun z => BitVec.getLsbD z i) h
  simpa [hm] using this.symm

theorem lt_of_andZero {x m : BitVec 64} (k : Nat) (h : 0#64 = x &&& m) (hm : ∀ i, k ≤ i → i < 64 → m.getLsbD i = true) :
    x.toNat < 2 ^ k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases h64 : i < 64
  · exact getLsbD_andZero h i (hm i hi h64)
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))

theorem not_low_bit (k : Nat) (c : BitVec 64) (hc : c.toNat < 2 ^ k) (i : Nat) (h1 : k ≤ i) (h2 : i < 64) :
    (~~~ c).getLsbD i = true := by
  rw [BitVec.getLsbD_not, decide_eq_true h2]
  have : c.getLsbD i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) h1))
  rw [this]; rfl

/-! ## Reading a text -/

theorem gateW_sound (X : Src) (A : Nat → SlabLin) (s : UInt8) (m : Nat) (act : Nat → Bool) (hA : IsMaskLin w A act m) :
    Sound T w (gateW X A s m) fun b => ∀ p, p < 4 * m → B w (at' b m) p = if act p then B w X p else s := by
  intro n h
  exact gate_sound (T := T) X A s m act hA n fun c hc => h c (by simpa [gate, gateW, bind, pure] using hc)

theorem fillers_sound (h : Shape) (F : Form) (P : Src) (g most cuts : Nat) (hgb : h.gb ≤ 64)
    (hm : ∀ v, v < h.V → (F.gap v).most < 2 ^ h.gb ∧ (F.gap v).most < 2 ^ 64)
    (hmost : ∀ v, v < h.V → w (most + v) = BitVec.ofNat 64 (F.gap v).most)
    (hcut : ∀ v, v < h.V → ∀ j, j < h.bw → w (cuts + v * h.bw + j) = packBits (fun p => decide ((F.gap v).start ≤ p)) j) :
    ∀ v, v ≤ h.V → Sound T w (fillers h P g most cuts v) fun _ => ∀ u, u < v →
      (w (g + u)).toNat ≤ (F.gap u).most ∧
        ∀ p, p < 4 * h.W → (F.gap u).start ≤ p → p < (F.gap u).start + (w (g + u)).toNat → B w P p = 48
  | 0, _ => Sound.pure fun _ h => absurd h (by omega)
  | v + 1, hv => by
    refine (fillers_sound h F P g most cuts hgb hm hmost hcut v (by omega)).bind fun _ ih => ?_
    refine (liftM_sound (assertLeW_sound w ⟨g + v⟩ ⟨most + v⟩)).bind fun _ hle => ?_
    have hmv := hm v (by omega)
    have hle' : (w (g + v)).toNat ≤ (F.gap v).most := by
      have : (w (g + v)).toNat ≤ (w (most + v)).toNat := hle
      rw [hmost v (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmv.2] at this; exact this
    refine (up_sound (g + v) h.bw h.gb _ hgb).bind fun U hU => ?_
    refine (emit_sound _).weaken fun _ hr u hu => ?_
    by_cases huv : u < v
    · exact ih u huv
    · have : u = v := by omega
      subst this
      refine ⟨hle', fun p hp h1 h2 => ?_⟩
      have hbw : 4 * h.W ≤ 64 * h.bw := by unfold Shape.bw; omega
      have hC := bitOf_pack (hcut u (by omega))
      have hrow := hr (.row _) (List.mem_map.2 ⟨p / 4, List.mem_range.2 (by omega), rfl⟩)
      have ha := andRow_eq hrow
      rw [eval_zero] at ha
      have hk : p % 4 < 4 := Nat.mod_lt _ (by decide)
      have hUp := hU p (by omega)
      rw [Nat.mod_eq_of_lt (by omega)] at hUp
      have hUf : bitOf w U p = false := by
        rw [hUp]
        by_cases hgp : (w (g + u)).toNat ≤ p
        · rw [hC, decide_eq_false (show ¬ (F.gap u).start ≤ p - (w (g + u)).toNat by omega)]; simp
        · simp [hgp]
      rw [← rep_byte 48 (p % 4) hk]
      refine beByte_u_congr hk hk fun i hi => ?_
      have m1 := spread_mask w (at' (cuts + u * h.bw) h.bw) 0 h.W p hp i hi
      have m2 := spread_mask w U 0 h.W p hp i hi
      simp only [wbit, Nat.add_zero, hC, hUf] at m1 m2
      have := getLsbD_andZero ha (8 * (3 - p % 4) + i) (by
        rw [eval_xor, BitVec.getLsbD_xor, m1, m2, decide_eq_true (show p < 64 * h.bw by omega), decide_eq_true h1]; rfl)
      rw [eval_xor, BitVec.getLsbD_xor, eval_src_id, eval_const] at this
      unfold wbit
      revert this
      cases (P.val w (p / 4)).getLsbD (8 * (3 - p % 4) + i) <;> cases (rep 48).getLsbD (8 * (3 - p % 4) + i) <;> simp

theorem dropAll_sound (h : Shape) (F : Form) (g cuts : Nat) (hgb : h.gb ≤ 64)
    (hg : ∀ v, v < h.V → (w (g + v)).toNat < 2 ^ h.gb)
    (hcut : ∀ v, v < h.V → ∀ j, j < h.bw → w (cuts + v * h.bw + j) = packBits (fun p => decide ((F.gap v).start ≤ p)) j) :
    ∀ (v : Nat) (X : Src), v ≤ h.V → (∀ p, 4 * h.W ≤ p → B w X p = 0) → Sound T w (dropAll h g cuts v X) fun Y =>
      ∀ p, B w Y p = squeeze (F.fillers (fun u => (w (g + u)).toNat) v) (B w X) p
  | 0, X, _, _ => Sound.pure fun _ => rfl
  | v + 1, X, hv, hX => by
    have hbw : 4 * h.W ≤ 64 * h.bw := by unfold Shape.bw; omega
    refine (drop_sound (g + v) h.W h.gb (F.gap v).start _ X hgb (hg v (by omega)) fun p hp => ?_).bind fun Y hY => ?_
    · rw [bitOf_pack (hcut v (by omega)), decide_eq_true (show p < 64 * h.bw by omega), Bool.true_and]
    · refine (dropAll_sound h F g cuts hgb hg hcut v Y (by omega) hY.2).weaken fun Z hZ p => ?_
      have e : B w Y = dropAt (F.gap v).start (w (g + v)).toNat (B w X) := by
        funext q
        by_cases hq : q < 4 * h.W
        · exact hY.1 q hq
        · rw [hY.2 q (by omega), dropAt, hX q (by omega), hX _ (by omega)]; simp
      rw [hZ p, e, fillers_succ, squeeze_append]; rfl

theorem total_sound (g a : Nat) : ∀ v, Sound T w (total g a v) fun b =>
    (w b).toNat = ((w a).toNat + sum (fun u => (w (g + u)).toNat) v) % 2 ^ 64
  | 0 => Sound.pure (by simp only [sum]; have := (w a).isLt; omega)
  | v + 1 => by
    refine (total_sound g a v).bind fun b hb => ?_
    refine (add_sound b (g + v)).weaken fun c hc => ?_
    rw [hc, BitVec.toNat_add, hb, sum]; omega

theorem b64Len_sound (L n : Nat) (hn : (w L).toNat = n) (h : n < 2 ^ 32) :
    Sound T w (b64Len L) fun t => (w t).toNat = (4 * n + 2) / 3 := by
  refine (words_sound _ _).bind fun t ht => ?_
  refine (words_sound _ _).bind fun r hr => ?_
  refine (words_sound _ _).bind fun t3 h3 => ?_
  refine (add_sound t3 r).bind fun s hs => ?_
  refine (emit_sound _).bind fun _ he => Sound.pure ?_
  have a1 := andRow_eq (ht 0 (by decide) _ (List.mem_singleton_self _))
  have a2 := andRow_eq (hr 0 (by decide) _ List.mem_cons_self)
  have a3 := andRow_eq (hr 0 (by decide) _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  rw [eval_zero, eval_word, eval_const] at a1 a2
  have t16 : (w t).toNat < 2 ^ 16 := lt_of_andZero 16 a1 (not_low_bit 16 _ (by decide))
  have r4 : (w r).toNat < 2 ^ 2 := lt_of_andZero 2 a2 (not_low_bit 2 _ (by decide))
  have r3 : (w r).toNat ≠ 3 := by
    intro e
    have b0 : (w r).getLsbD 0 = true := by show (w r).toNat.testBit 0 = true; rw [e]; rfl
    have b1 : (w r).getLsbD 1 = true := by show (w r).toNat.testBit 1 = true; rw [e]; rfl
    have := congrArg (fun z => BitVec.getLsbD z 0) a3
    simp only [eval_zero, BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
    rw [bitMask_bit _ _ (by decide) _ _ (by decide), bitMask_bit _ _ (by decide) _ _ (by decide), b0, b1] at this
    cases this
  have e3 := addRow1_sound (w := w) (by rw [sll_eval _ _ (by decide), sll_eval _ _ (by decide), shl_shl])
    (by rw [sll_eval _ _ (by decide), sll_eval _ _ (by decide), shl_shl]) (h3 0 (by decide) _ (List.mem_singleton_self _))
  rw [sll_eval _ _ (by decide), sll_eval _ _ (by decide)] at e3
  have e := (eqLin_sat_iff w _ _).1 (he _ (List.mem_singleton_self _))
  rw [eval_word, eval_xor, eval_const, sll_eval _ _ (by decide)] at e
  have e3 : w t3 = _ := e3
  have h3' : (w t3).toNat = 3 * (w t).toNat := by
    rw [e3]
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hs' : (w s).toNat = 3 * (w t).toNat + (w r).toNat := by rw [hs, BitVec.toNat_add, h3']; omega
  have e' := congrArg BitVec.toNat e
  have hx : (w L <<< 2 ^^^ 2#64).toNat = n * 2 ^ 2 + 2 := by
    rw [BitVec.toNat_xor, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hn, Nat.mod_eq_of_lt (by omega)]
    exact shl_xor_add n 2 2 (by decide)
  rw [hx, hs'] at e'
  omega

/-- The thirty-two bytes eight consecutive words hold. -/
def digest (w : Nat → BitVec 64) (b : Nat) : List UInt8 := take (B w (at' b 8)) 32

/-- What reading a text establishes. -/
structure Read (b64 : Bool) (h : Shape) (F : Form) (pre : Nat → UInt32) (start a : Nat) (w : Nat → BitVec 64) (t : TextOut)
    (g : Nat → Nat) (L : Nat) : Prop where
  filled : Filled h F (B w (at' t.P h.W)) g L
  digest : digest w t.e = sha256 (stream pre (16 * a) ++ (take (B w (at' t.msg (16 * h.K))) start ++
    encode b64 (filledText h F (B w (at' t.P h.W)) g L)))
  doc : ∀ p, p < 4 * h.W → B w t.J p = squeeze (F.fillers g h.V) (B w (at' t.P h.W)) p
  gaps : ∀ v, g v = (w (t.gaps + v)).toNat
  L : (w t.L).toNat = L

set_option maxRecDepth 20000 in
theorem readText_sound (b64 : Bool) (h : Shape) (S hv : Nat → Nat) (shift : Bool) (F : Form) (pre : Nat → UInt32) (start a : Nat)
    (hT : T[0]? = some (byteTable b64Val)) (hok : FormOk b64 h F start a shift)
    (hh : ∀ (i : Nat) (_ : i < 8), u (w (hv i)) = (iterW pre a shaH0)[i])
    (hreg : ∀ k j rg, (sheetRegions h F start a)[k]? = some rg → j < rg.1 → w (S k + j) = rg.2 j) :
    Sound T w (readText b64 h S hv shift) fun t => ∃ g L, Read b64 h F pre start a w t g L := by
  have h19 : (2 : Nat) ^ 19 < 2 ^ 32 := by decide
  have hbig := hok.big
  have hcap := hok.cap
  have hlenT : F.len ≤ 2 * textLen b64 F.len := by
    cases b64 <;> simp only [textLen, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hmostlt : ∀ v, v < h.V → (F.gap v).most ≤ F.len := by
    intro v hv
    have : ∀ d v, v + d + 1 = h.V → (F.gap v).start + (F.gap v).most ≤ F.len := by
      intro d
      induction d with
      | zero => intro v hv; exact hok.last v hv
      | succ d ih => intro v hv; have := ih (v + 1) (by omega); have := hok.order v (by omega); omega
    have := this (h.V - 1 - v) v (by omega); omega
  unfold readText
  refine (words_sound _ _).bind fun M _ => ?_
  refine (words_sound _ _).bind fun P _ => ?_
  refine (words_sound _ _).bind fun g _ => ?_
  refine (words_sound _ _).bind fun L _ => ?_
  refine (emit_sound _).bind fun _ hm => ?_
  have hlit := litRows_sound _ _ _ F.lits (isLit_of fun j hj => hreg 0 j _ rfl hj) hm
  have hcut : ∀ v, v < h.V → ∀ j, j < h.bw →
      w (S 3 + v * h.bw + j) = packBits (fun p => decide ((F.gap v).start ≤ p)) j := by
    intro v hv j hj
    have hlt : v * h.bw + j < h.V * h.bw :=
      Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; omega : v * h.bw + j < (v + 1) * h.bw) (Nat.mul_le_mul_right _ hv)
    have := hreg 3 (v * h.bw + j) _ rfl hlt
    rw [Nat.add_assoc, this]
    have e1 : (v * h.bw + j) / h.bw = v := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
    have e2 : (v * h.bw + j) % h.bw = j := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    simp only [e1, e2]
  refine (fillers_sound h F _ g (S 2) (S 3) hok.gb (fun v hv => ⟨hok.most v hv, by have := hmostlt v hv; omega⟩)
    (fun v hv => hreg 2 v _ rfl hv) hcut h.V (Nat.le_refl _)).bind fun _ hfill => ?_
  have hH : ∀ p, bitOf w (at' (S 1) h.bw) p = F.strs p := by
    intro p
    rw [bitOf_pack (fun j hj => hreg 1 j (h.bw, packBits F.strs) rfl hj)]
    by_cases hp : p < 64 * h.bw
    · simp [hp]
    · have : F.pads[p]? = none := List.getElem?_eq_none (by
        have : F.pads.length = F.len := rfl
        unfold Shape.bw at hp; omega)
      simp [hp, Form.strs, this]
  refine (gateW_sound _ _ 48 h.W _ (spread_mask w (at' (S 1) h.bw) 0 h.W)).bind fun y hy => ?_
  refine (strCheck_sound y h.W _).bind fun esc hstr => ?_
  refine (total_sound g L h.V).bind fun n hn => ?_
  refine (emit_sound _).bind fun _ hlen => ?_
  have s4 : ∀ j, j < 3 → w (S 4 + j) = BitVec.ofNat 64 (if j = 0 then F.len else if j = 1 then start else 512 * a) :=
    fun j hj => hreg 4 j _ rfl hj
  let gn : Nat → Nat := fun v => (w (g + v)).toNat
  have hgm : ∀ v, v < h.V → gn v ≤ (F.gap v).most := fun v hv => (hfill v hv).1
  have hsum := sum_le_len hok gn hgm
  have hL : (w L).toNat + sum gn h.V = F.len := by
    have := (eqLin_sat_iff w _ _).1 (hlen _ (List.mem_singleton_self _))
    rw [eval_word, eval_word] at this
    have h0 := s4 0 (by decide)
    rw [Nat.add_zero] at h0
    rw [h0] at this
    have := congrArg BitVec.toNat this
    simp only [↓reduceIte, BitVec.toNat_ofNat] at this
    rw [hn] at this
    have := (w L).isLt
    have e : sum (fun u => (w (g + u)).toNat) h.V = sum gn h.V := rfl
    omega
  -- the message's length
  have hTlen : Sound T w (charsOf b64 L) fun t => (w t).toNat = textLen b64 (w L).toNat := by
    unfold charsOf
    cases b64 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, textLen]; exact Sound.pure rfl
    | true => simp only [↓reduceIte, textLen]; exact b64Len_sound L _ rfl (by omega)
  refine hTlen.bind fun t ht => ?_
  have hmono := textLen_mono b64 (show (w L).toNat ≤ F.len by omega)
  refine (add_sound (S 4 + 1) t).bind fun l hl => ?_
  have w1 : (w (S 4 + 1)).toNat = start := by
    have := hok.hstart
    rw [s4 1 (by decide)]
    simp only [Nat.one_ne_zero, ↓reduceIte, BitVec.toNat_ofNat]; omega
  have w2 : (w (S 4 + 2)).toNat = 512 * a := by
    rw [s4 2 (by decide)]
    simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, BitVec.toNat_ofNat]; omega
  have hl' : (w l).toNat = start + textLen b64 (w L).toNat := by
    rw [hl, BitVec.toNat_add, w1, ht]; omega
  refine (words_sound _ _).bind fun N hN => ?_
  have eN := addRow1_sound (w := w) (by rw [sll_eval _ _ (by decide), sll_eval _ _ (by decide), shl_shl])
    (by rw [sll_eval _ _ (by decide), sll_eval _ _ (by decide), shl_shl]) (hN 0 (by decide) _ (List.mem_singleton_self _))
  rw [sll_eval _ _ (by decide), sll_eval _ _ (by decide)] at eN
  have hN' : (w N).toNat = 8 * (64 * a + (start + textLen b64 (w L).toNat)) := by
    have eN : w N = _ := eN
    rw [eN]
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hl', w2]; omega
  have hbl : blocks (start + textLen b64 (w L).toNat) ≤ h.K := by
    have := hok.hblocks; unfold blocks at this ⊢; omega
  refine (hashText_sound hv M h.K h.r l N (if b64 then 65 else 0) a (start + textLen b64 (w L).toNat) (iterW pre a shaH0) hh
    hok.r hl' (by have := hok.bits; omega) hbl hN' (by omega)).bind fun out hout => ?_
  obtain ⟨hdig, hpad, hY⟩ := hout
  have hroom : 4 * h.nc b64 + start ≤ 64 * h.K := by
    have := hok.hstart
    rcases hok.room with h1 | ⟨h1, h2⟩
    · omega
    · have := hok.hshift h1; omega
  have hX : Sound T w (textFrom shift (S 4 + 1) (h.nc b64) out.2) fun X =>
      ∀ p, p < 4 * h.nc b64 → B w X p = B w out.2 (start + p) := by
    unfold textFrom
    cases hs : shift with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Sound.pure fun p _ => by rw [hok.hshift hs, Nat.zero_add]
    | true =>
      simp only [↓reduceIte]
      refine (window_sound (S 4 + 1) (h.nc b64) 6 _ (by decide)).weaken fun X hX p hp => ?_
      rw [hX p hp, w1, Nat.mod_eq_of_lt hok.hstart, Nat.add_comm]
  refine hX.bind fun X hX => ?_
  -- the document
  have hJ : Sound T w (decode b64 X h.Q) fun J => (∀ p, (w L).toNat ≤ p → p < 4 * h.W → B w J p = 0) →
      encode b64 (take (B w J) (w L).toNat) = take (B w X) (textLen b64 (w L).toNat) := by
    unfold decode
    cases b64 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, encode, textLen]; exact Sound.pure fun _ => rfl
    | true =>
      simp only [↓reduceIte, encode, textLen]
      refine (b64Dec_sound X (4 * h.Q) hT).weaken fun J hJ hz => ?_
      have hW : 4 * h.W = 12 * h.Q := by unfold Shape.W; omega
      exact base64url_groups (4 * h.Q) _ (B w X) (B w J) (by omega) (fun p h1 h2 => hz p h1 (by omega)) hJ
  refine hJ.bind fun J hJ => ?_
  refine (dropAll_sound h F g (S 3) hok.gb (fun v hv => Nat.lt_of_le_of_lt (hgm v hv) (hok.most v hv)) hcut h.V _ (Nat.le_refl _)
    (B_past w P h.W)).bind fun D hD => ?_
  refine (emit_sound _).bind fun _ hDJ => Sound.pure ⟨gn, (w L).toNat, ?_⟩
  have hdoc : ∀ p, p < 4 * h.W → B w J p = squeeze (F.fillers gn h.V) (B w (at' P h.W)) p := by
    intro p hp
    have hk : p % 4 < 4 := Nat.mod_lt _ (by decide)
    have ha := andRow_eq (hDJ (.row _) (List.mem_map.2 ⟨p / 4, List.mem_range.2 (by omega), rfl⟩))
    rw [eval_zero] at ha
    rw [← hD p]
    refine beByte_u_congr hk hk fun i hi => ?_
    have := getLsbD_andZero ha (8 * (3 - p % 4) + i) (ones32_bit _ _ (by omega))
    rw [eval_xor, BitVec.getLsbD_xor, eval_src_id, eval_src_id] at this
    unfold wbit
    revert this
    cases (D.val w (p / 4)).getLsbD (8 * (3 - p % 4) + i) <;> cases (J.val w (p / 4)).getLsbD (8 * (3 - p % 4) + i) <;> simp
  have hzero : ∀ p, F.len ≤ p → B w (at' P h.W) p = 0 := by
    intro p hp
    by_cases h1 : p < 4 * h.W
    · exact hlit p h1 0 (by
        have : F.pads[p]? = none := List.getElem?_eq_none hp
        simp [Form.lits, this])
    · exact B_past w P h.W p (by omega)
  have hpast := squeeze_past hok gn hgm h.V F.len _ (Nat.le_refl _) hzero fun u hu => by
    have := hok.last u hu; have := hgm u (by omega); omega
  have hEnc := hJ fun p h1 h2 => by rw [hdoc p h2]; exact hpast p (by omega)
  have htake : take (B w J) (w L).toNat = filledText h F (B w (at' P h.W)) gn (w L).toNat :=
    take_congr fun p hp => hdoc p (by omega)
  have htnc : textLen b64 (w L).toNat ≤ 4 * h.nc b64 := by
    have hW : 4 * h.W = 12 * h.Q := by unfold Shape.W; omega
    unfold Shape.nc textLen
    cases b64 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  refine ⟨⟨fun p c hc => ?_, hgm, fun v hv p h1 h2 => ?_, ?_, hL⟩, ?_, hdoc, fun _ => rfl, rfl⟩
  · have hlt : p < F.len := (List.getElem?_eq_some_iff.1 hc).1
    exact hlit p (by omega) c (by simp [Form.lits, hc])
  · refine (hfill v hv).2 p ?_ h1 h2
    have : ∀ d v, v + d + 1 = h.V → (F.gap v).start + (F.gap v).most ≤ F.len := by
      intro d
      induction d with
      | zero => intro v hv; exact hok.last v hv
      | succ d ih => intro v hv; have := ih (v + 1) (by omega); have := hok.order v (by omega); omega
    have := this (h.V - 1 - v) v (by omega); have := hgm v hv
    have e : gn v = (w (g + v)).toNat := rfl
    omega
  · obtain ⟨st, hs⟩ := hstr
    have hyv : ∀ p, p < 4 * h.W → B w (at' y h.W) p = if F.strs p then B w (at' P h.W) p else 48 := fun p hp => by
      have := hy p hp
      simp only [Nat.add_zero, hH] at this
      exact this
    refine ⟨st, hs.start, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp h1 => ?_⟩
    · have := hs.low p hp; rw [hyv p hp] at this; exact this
    · have := hs.quote p hp; rw [hyv p hp] at this; exact this
    · have := hs.next p hp; rw [hyv p hp] at this; exact this
    · rw [← hH]; exact hs.stop p hp h1
  · have hsha := sha256_midstate pre (fun j => u (w (M + j))) a (blocks (start + textLen b64 (w L).toNat))
      (start + textLen b64 (w L).toNat) (by unfold blocks; omega) fun p h1 h2 => by
        rw [stream_getD _ _ _ (by omega), ← B_at' w M (16 * h.K) p (by omega)]
        exact hpad p h1 h2
    have hB : (stream (fun j => u (w (M + j))) (16 * blocks (start + textLen b64 (w L).toNat))).take
        (start + textLen b64 (w L).toNat) = take (B w (at' M (16 * h.K))) (start + textLen b64 (w L).toNat) := by
      have hle : start + textLen b64 (w L).toNat ≤ 64 * blocks (start + textLen b64 (w L).toNat) := by unfold blocks; omega
      rw [stream_eq_take, take_take _ _ _ (by omega)]
      exact take_congr fun p hp => by rw [B_at' _ _ _ _ (by omega), B_at' _ _ _ _ (by omega)]
    have htext : take (fun p => B w (at' M (16 * h.K)) (start + p)) (textLen b64 (w L).toNat) =
        take (B w X) (textLen b64 (w L).toNat) :=
      take_congr fun p hp => by rw [hX p (by omega), hY _ (by omega), ite_eq_left (by omega)]
    rw [← htake, hEnc, ← htext, ← take_add, ← hB, hsha]
    apply list_ext_getD
    · rw [digest, length_take, length_digestBytes]
    · intro p hp
      rw [digest, length_take] at hp
      rw [digest, take_getD _ _ _ hp, B_at' _ _ _ _ (by omega), digestBytes_getD _ _ hp, hdig _ (by omega)]
      simp [vget, show p / 4 < 8 by omega]

/-! ## The lengths CBOR writes -/

/-- The lengths a signed item writes are those of its bytes `f`: `D8 18 58 n` before `n` bytes, and at `o` the head of a CBOR text
that takes `m` bytes with its head. -/
structure CborLens (F : Form) (f : Nat → UInt8) (g : Nat → Nat) (L : Nat) : Prop where
  item : f 0 = 0xD8 ∧ f 1 = 0x18 ∧ f 2 = 0x58 ∧ (f 3).toNat + 4 = L
  text : ∀ o n, F.cborCell = some (o, n) →
    (1 ≤ n - g 0 ∧ n - g 0 ≤ 24 ∧ (f o).toNat = 95 + (n - g 0)) ∨
    (26 ≤ n - g 0 ∧ f o = 0x78 ∧ (f (o + 1)).toNat + 2 = n - g 0)

/-- What the verifier checks of the form of a signed CBOR item. -/
structure CborOk (h : Shape) (F : Form) : Prop where
  cap : 4 * h.W ≤ 256
  min : ∀ g : Nat → Nat, (∀ v, v < h.V → g v ≤ (F.gap v).most) → 4 + sum g h.V ≤ F.len
  cell : ∀ o n, F.cborCell = some (o, n) → h.V = 1 ∧ F.gap 0 = ⟨o, n - 1⟩ ∧ 0 < n ∧ n < 256 ∧ o + n ≤ F.len

def headLits (m : Nat) : Lits := fun p =>
  if m ≤ 24 then (if p = 0 then some (UInt8.ofNat (95 + m)) else none)
  else if p = 0 then some 0x78 else if p = 1 then some (UInt8.ofNat (m - 2)) else none

set_option maxRecDepth 100000 in
theorem headWord_lits : ∀ m : Fin 256, m.val ≠ 0 → m.val ≠ 25 → headWord m.val = packLits (headLits m.val) 0 := by
  decide +kernel

theorem headWord_bad : headWord 25 = 1#64 := rfl

theorem cborLengths_sound (h : Shape) (F : Form) (t : TextOut) (c : Nat) (f : Nat → UInt8) (g : Nat → Nat) (L : Nat)
    (hT : T[3]? = some headTable) (hok : CborOk h F) (hc : ∀ j, j < 3 → w (c + j) = cborWords F j)
    (hJ : ∀ p, p < 4 * h.W → B w t.J p = f p) (hW : 0 < h.W) (hcap : F.len ≤ 4 * h.W)
    (hg : ∀ v, v < h.V → g v ≤ (F.gap v).most) (hgw : g 0 = (w t.gaps).toNat) (hL : L + sum g h.V = F.len) (hLw : (w t.L).toNat = L) :
    Sound T w (cborLengths t c) fun _ => CborLens F f g L := by
  have hmin := hok.min g hg
  have hcapW := hok.cap
  unfold cborLengths
  refine (words_sound _ _).bind fun s hs => ?_
  refine (emit_sound _).bind fun _ h0 => ?_
  have es := addRow1_sound (w := w) (by rw [sll_eval _ _ (by decide), sll_eval _ _ (by decide), shl_shl])
    (by simp only [eval_const]; exact dbl _) (hs 0 (by decide) _ (List.mem_singleton_self _))
  rw [sll_eval _ _ (by decide), eval_const] at es
  have es' : (w s).toNat = 0xD8185800 + (L - 4) := by
    have es : w s = _ := es
    rw [es, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hLw]; omega
  have hbyte : ∀ p, p < 4 → f p = beByte (u (w s)) p := by
    intro p hp
    have ha := andRow_eq (h0 _ (List.mem_singleton_self _))
    rw [eval_zero] at ha
    rw [← hJ p (by omega), B, show p / 4 = 0 by omega, show p % 4 = p by omega]
    refine beByte_u_congr hp hp fun i hi => ?_
    have := getLsbD_andZero ha (8 * (3 - p) + i) (ones32_bit _ _ (by omega))
    rw [eval_xor, BitVec.getLsbD_xor, eval_src_id, eval_word] at this
    unfold wbit
    revert this
    cases (t.J.val w 0).getLsbD (8 * (3 - p) + i) <;> cases (w s).getLsbD (8 * (3 - p) + i) <;> simp
  have hus : (u (w s)).toNat = 0xD8185800 + (L - 4) := by
    show ((w s).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth, es']; omega
  have hitem : f 0 = 0xD8 ∧ f 1 = 0x18 ∧ f 2 = 0x58 ∧ (f 3).toNat + 4 = L := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hbyte 0 (by decide)]; simp only [beByte, hus]; apply UInt8.toNat_inj.1; rw [UInt8.toNat_ofNat']; show _ = 216; omega
    · rw [hbyte 1 (by decide)]; simp only [beByte, hus]; apply UInt8.toNat_inj.1; rw [UInt8.toNat_ofNat']; show _ = 24; omega
    · rw [hbyte 2 (by decide)]; simp only [beByte, hus]; apply UInt8.toNat_inj.1; rw [UInt8.toNat_ofNat']; show _ = 88; omega
    · rw [hbyte 3 (by decide)]; simp only [beByte, hus]; rw [UInt8.toNat_ofNat']; omega
  refine (words_sound _ _).bind fun m _ => ?_
  refine (add_sound m t.gaps).bind fun v hv => ?_
  refine (emit_sound _).bind fun _ h1 => ?_
  refine (words_sound _ _).bind fun i hi => ?_
  refine (words_sound _ _).bind fun e he => ?_
  refine (window_sound (c + 1) 1 itemOffBits t.J (by decide)).bind fun D hD => ?_
  refine (emit_sound _).bind fun _ hlit => ?_
  refine (emit_sound _).bind fun _ hbad => Sound.pure ⟨hitem, fun o n hcell => ?_⟩
  obtain ⟨hV, hgap, hn0, hn, hon⟩ := hok.cell o n hcell
  have c0 := hc 0 (by decide); have c1 := hc 1 (by decide); have c2 := hc 2 (by decide)
  simp only [cborWords, hcell, Nat.add_zero, ↓reduceIte, Nat.one_ne_zero, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide] at c0 c1 c2
  have hg0 := hg 0 (by omega)
  rw [hgap] at hg0
  simp only at hg0
  -- the length
  have e1 := andRow_eq (h1 _ (List.mem_singleton_self _))
  rw [eval_zero, eval_xor, eval_word, eval_word, eval_word, c0, BitVec.and_allOnes] at e1
  have e2 : w v = w (c + 2) := by
    have := BitVec.xor_eq_zero_iff.1 e1.symm; exact this
  rw [hv, c2] at e2
  have hm : (w m).toNat = n - g 0 := by
    have := congrArg BitVec.toNat e2
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, ← hgw] at this
    have := (w m).isLt; omega
  have hiw : w i = w m := by
    have := andRow_eq (hi 0 (by decide) _ (List.mem_singleton_self _))
    rw [eval_word, eval_word, eval_word, c0, BitVec.and_allOnes] at this; exact this
  obtain ⟨decl, hd, _, _, hval⟩ : (ShoutReadRow.mk 3 (SlabLin.word i) [SlabLin.word (e + 0)]).Sat T w :=
    he 0 (by decide) _ (List.mem_singleton_self _)
  simp only [hT, Option.some.injEq] at hd
  subst hd
  have hval := hval 0 (by simp)
  simp only [List.getElem_cons_zero, eval_word, hiw, Nat.add_zero] at hval
  have hm1 : 1 ≤ (w m).toNat := by omega
  have hm256 : (w m).toNat < 256 := by omega
  have hent : w e = headWord (w m).toNat := by
    rw [hval]
    simp only [headTable, ShoutTableDecl.entryWord]
    rw [List.getD_eq_getElem?_getD (l := (List.range 256).map _), List.getElem?_map, List.getElem?_range hm256]
    simp only [Option.map_some, Option.getD_some, show (w m).toNat ≠ 0 by omega, ↓reduceIte]
    rfl
  have h25 : (w m).toNat ≠ 25 := by
    intro h25
    rw [h25, headWord_bad] at hent
    have := andRow_eq (hbad _ (List.mem_singleton_self _))
    rw [eval_zero, eval_word, eval_const, hent] at this
    exact absurd this (by decide)
  have hl := headWord_lits ⟨_, hm256⟩ (by simp only; omega) h25
  simp only at hl
  have hb := litRows_sound D (e + ·) 1 (headLits (w m).toNat) (isLit_of fun j hj => by
    have : j = 0 := by omega
    subst this; rw [Nat.add_zero, hent, hl]) hlit
  have hoff : (w (c + 1)).toNat % 2 ^ itemOffBits = o := by
    rw [c1, BitVec.toNat_ofNat, show 2 ^ itemOffBits = 256 from rfl]; omega
  have hDf : ∀ p, p < 4 → o + p < 4 * h.W → B w D p = f (o + p) := fun p hp h2 => by
    rw [hD p (by omega), hoff, Nat.add_comm, hJ _ h2]
  by_cases h24 : (w m).toNat ≤ 24
  · left
    refine ⟨by omega, by omega, ?_⟩
    have := hb 0 (by decide) (UInt8.ofNat (95 + (w m).toNat)) (by simp [headLits, h24])
    rw [hDf 0 (by decide) (by omega)] at this
    rw [show o = o + 0 from rfl, this, UInt8.toNat_ofNat']; omega
  · right
    have h3 := hb 0 (by decide) 0x78 (by simp [headLits, h24])
    have h4 := hb 1 (by decide) (UInt8.ofNat ((w m).toNat - 2)) (by simp [headLits, h24])
    rw [hDf 0 (by decide) (by omega)] at h3
    rw [hDf 1 (by decide) (by omega)] at h4
    refine ⟨by omega, h3, ?_⟩
    rw [h4, UInt8.toNat_ofNat']; omega

/-! ## An opened claim -/

/-- A claim was opened: a disclosure that is its form, filled, whose digest the document holds at one of
the digest places, and whose number is in range. `f` is its padded text, and `doc` the padded document. -/
structure ItemHolds (z : Size) (i : Item) (slots : Nat → Nat) (doc f : Nat → UInt8) (g : Nat → Nat) (L : Nat)
    (v : BitVec 64) : Prop where
  filled : Filled z.item i.form f g L
  place : ∃ k, k < 2 ^ slotBits ∧
    Written z.b64 (sha256 (encode z.b64 (filledText z.item i.form f g L))) fun p => doc (slots k + p)
  num : NumHolds i.num f v
  cbor : z.b64 = false → CborLens i.form (squeeze (i.form.fillers g z.item.V) f) g L

/-- What the verifier checks of an opened claim's statement. -/
structure ItemOk (z : Size) (i : Item) : Prop where
  form : FormOk z.b64 z.item i.form 0 0 false
  off : i.num.off < 2 ^ itemOffBits
  lo : i.num.lo < 2 ^ 64
  hi : i.num.hi < 2 ^ 64
  cap : i.num.active ≤ 19
  cbor : z.b64 = false → CborOk z.item i.form ∧ 0 < z.item.W

set_option maxRecDepth 20000 in
theorem openItem_sound (z : Size) (doc : Src) (h0 r : Nat) (i : Item) (slots : Nat → Nat)
    (hT0 : T[0]? = some (byteTable b64Val)) (hT1 : T[1]? = some (byteTable digVal))
    (hT2 : T[2]? = some (slotTable z)) (hT3 : T[3]? = some headTable) (hok : ItemOk z i)
    (hh : ∀ (j : Nat) (_ : j < 8), u (w (h0 + j)) = shaH0[j])
    (hslot : ∀ j, j < 2 ^ slotBits → w (R z 6 + j) = BitVec.ofNat 64 (slots j) ∧ slots j < 2 ^ offBits)
    (hreg : ∀ k j rg, (itemRegions z i)[k]? = some rg → j < rg.1 → w (R z (r + k) + j) = rg.2 j) :
    Sound T w (openItem z doc h0 r) fun o => ∃ g L,
      ItemHolds z i slots (B w doc) (B w (at' o.text.P z.item.W)) g L (w o.num) := by
  unfold openItem
  refine (readText_sound z.b64 z.item (fun i => R z (r + i)) (h0 + ·) false i.form (fun _ => 0) 0 0 hT0 hok.form
    (fun j hj => by rw [hh j hj]; rfl) fun k j rg hk hj => hreg k j rg ?_ hj).bind fun t ⟨g, L, ht⟩ => ?_
  · have hlt : k < (sheetRegions z.item i.form 0 0).length := (List.getElem?_eq_some_iff.1 hk).1
    rw [itemRegions, List.getElem?_append_left hlt]; exact hk
  refine (words_sound _ _).bind fun p _ => ?_
  refine (emit_sound _).bind fun _ hrd => ?_
  obtain ⟨decl, hd, _, haddr, hv⟩ : (ShoutReadRow.mk 2 (SlabLin.word p) [SlabLin.word (p + 1)]).Sat T w :=
    hrd _ (List.mem_singleton_self _)
  simp only [hT2, Option.some.injEq] at hd
  subst hd
  have hv0 := hv 0 (by simp)
  simp only [List.getElem_cons_zero, eval_word, slotTable, ShoutTableDecl.entryWord, Nat.mul_one, Nat.add_zero] at hv0 haddr
  obtain ⟨hs1, hs2⟩ := hslot _ haddr
  rw [hs1] at hv0
  refine (field_sound z doc (p + 1) hT0 _ hv0 hs2).bind fun D hD => ?_
  refine (emit_sound _).bind fun _ heq => ?_
  refine (numIn_sound _ _ _ _ i.num hT1 (by decide) hok.off hok.lo hok.hi hok.cap
    (fun j hj => hreg 5 j _ rfl hj) (fun j hj => hreg 6 j _ rfl hj)).bind fun v hn => ?_
  have hc : Sound T w (lengthsOf z.b64 t (R z (r + 7))) fun _ =>
      z.b64 = false → CborLens i.form (squeeze (i.form.fillers g z.item.V) (B w (at' t.P z.item.W))) g L := by
    unfold lengthsOf
    cases hb : z.b64 with
    | true => simp only [↓reduceIte]; exact Sound.pure fun h => by cases h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine (cborLengths_sound z.item i.form t _ _ g L hT3 (hok.cbor hb).1 (fun j hj => hreg 7 j _ rfl hj) ht.doc (hok.cbor hb).2
        hok.form.cap ht.filled.most (ht.gaps 0) ht.filled.len ht.L).weaken fun _ h _ => h
  refine hc.bind fun m hm => Sound.pure ⟨g, L, ht.filled, ⟨(w p).toNat, haddr, ?_⟩, hn, hm⟩
  have hdig : key w D = sha256 (encode z.b64 (filledText z.item i.form (B w (at' t.P z.item.W)) g L)) := by
    have hd := ht.digest
    simp only [Nat.mul_zero, show stream (fun _ => (0 : UInt32)) 0 = [] from rfl, show ∀ f, take f 0 = [] from fun _ => rfl,
      List.nil_append] at hd
    rw [← hd]
    refine take_congr fun q hq => ?_
    rw [B_at' _ _ _ _ (by omega), B]
    have hr := andRow_eq (heq (.row _) (List.mem_map.2 ⟨q / 4, List.mem_range.2 (by omega), rfl⟩))
    refine beByte_u_congr (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) fun i hi => ?_
    rw [eval_zero] at hr
    have hbit := getLsbD_andZero hr (8 * (3 - q % 4) + i) (ones32_bit w _ (by omega))
    rw [eval_xor, BitVec.getLsbD_xor, eval_src_id, eval_word] at hbit
    unfold wbit
    revert hbit
    cases (D.val w (q / 4)).getLsbD (8 * (3 - q % 4) + i) <;>
      cases (w (t.e + q / 4)).getLsbD (8 * (3 - q % 4) + i) <;> simp
  rw [← hdig]
  exact hD

/-! ## The pseudonym and the bus port -/

/-- Eight bytes, big-endian, as a word. -/
def wordBE (f : Nat → UInt8) (j : Nat) : BitVec 64 :=
  packBytes f (2 * j) <<< 32 ||| packBytes f (2 * j + 1)

/-- The first `n` words of a byte string. -/
def wordsBE (f : Nat → UInt8) (n : Nat) : List (BitVec 64) := (List.range n).map (wordBE f)

theorem packBytes_bit (f : Nat → UInt8) (p i : Nat) (hp : p < 4) (hi : i < 8) (j : Nat) :
    (packBytes f j).getLsbD (8 * (3 - p) + i) = (f (4 * j + p)).toBitVec.getLsbD i := by
  have h := beByte_u_bit (packBytes f j) p i hp hi
  have e := packBytes_byte f (4 * j + p)
  rw [show (4 * j + p) / 4 = j by omega, show (4 * j + p) % 4 = p by omega] at e
  rw [e, wbit] at h
  exact h.symm

theorem pairLin_eval (X : Src) (j : Nat) : (pairLin X j).eval w = wordBE (B w X) j := by
  have low : ∀ (k m : Nat), m < 32 → (X.val w k).getLsbD m = (packBytes (B w X) k).getLsbD m := by
    intro k m hm
    have h1 := packBytes_bit (B w X) (3 - m / 8) (m % 8) (by omega) (Nat.mod_lt _ (by decide)) k
    have h2 := beByte_u_bit (X.val w k) (3 - m / 8) (m % 8) (by omega) (Nat.mod_lt _ (by decide))
    rw [show 8 * (3 - (3 - m / 8)) + m % 8 = m by omega] at h1
    rw [wbit, show 8 * (3 - (3 - m / 8)) + m % 8 = m by omega] at h2
    rw [h1, ← h2, B, show (4 * k + (3 - m / 8)) / 4 = k by omega, show (4 * k + (3 - m / 8)) % 4 = 3 - m / 8 by omega]
  have high : ∀ k m, 32 ≤ m → (packBytes (B w X) k).getLsbD m = false := fun k m hm =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packBytes_lt _ _) (Nat.pow_le_pow_right (by decide) hm))
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [pairLin, eval_xor, BitVec.getLsbD_xor, eval_src _ _ _ _ _ hi, eval_src _ _ _ _ _ hi, wordBE,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and]
  have hm : (MaskCode.mk 6 0 31).bit i = decide (i ≤ 31) := by
    simp only [MaskCode.bit, MaskCode.period]
    congr 1; show ((i + 64 - 0) % 64 ≤ 31) = _; apply propext; omega
  have h32 : (32 : UInt8).toNat = 32 := rfl
  simp only [SlabShiftOp.src, h32, hm]
  by_cases h : i < 32
  · rw [ite_eq_right (by omega), decide_eq_true (show i ≤ 31 by omega), ite_eq_left rfl]
    simp only [Option.elim, Bool.false_xor, h, decide_true, Bool.not_true, Bool.false_and, Bool.false_or]
    rw [← low _ _ h]
    congr 1; show (min (i + 0) 63 + 0) % 64 = i; omega
  · rw [ite_eq_left (by omega), decide_eq_false (show ¬ i ≤ 31 by omega), ite_eq_right (by simp)]
    simp only [Option.elim, Bool.xor_false, h, decide_false, Bool.not_false, Bool.true_and]
    rw [high (2 * j + 1) i (by omega), Bool.or_false, low (2 * j) (i - 32) (by omega)]

theorem vec_vals (b n : Nat) : (vec b n).vals w = (List.range n).map fun j => w (b + j) := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [WVec.vals, vec, List.getElem_map, allocRangeWords_getElem, List.getElem_range, WWord.val]

theorem pairs_sound (X : Src) (n : Nat) : Sound T w (pairs X n) fun b => (vec b n).vals w = wordsBE (B w X) n := by
  refine (words_sound _ _).weaken fun b hb => ?_
  rw [vec_vals, wordsBE]
  refine List.map_congr_left fun j hj => ?_
  have := (eqLin_sat_iff w _ _).1 (hb j (List.mem_range.1 hj) _ (List.mem_singleton_self _))
  rwa [eval_word, pairLin_eval] at this

theorem hash1_sound {n : Nat} (tag : List UInt8) (msg : WVec n) :
    Sound T w (hash1 tag msg) fun out => out.vals w = hash32Lo tag (msg.vals w) := by
  refine (words_sound _ _).bind fun b _ => ?_
  refine (emit_sound _).bind fun _ hp => ?_
  refine (liftM_sound (absorbIntoSlotW_sound w b tag msg 0x1F (hp (.perm b) (List.mem_singleton_self _)))).weaken
    fun out h => ?_
  rw [h]; exact turboShake1Block32_eq_hash32Lo tag _

/-- The blinding words of a credential: a hash of 32 bytes of its first opened claim, which hold the
issuer's salt, and of the holder's key. -/
def credBlind (salt x y : Nat → UInt8) : List (BitVec 64) :=
  (hash32Lo credSecretTag (wordsBE salt 4 ++ wordsBE x 4 ++ wordsBE y 4)).take 3

/-- The outputs `UniformBlindVc` also has: the pseudonym for the scope, and the bus port over an attribute leaf
holding the numbers `attrs`, under some salt. -/
def OutputsHold (s : Stmt) (attrs blind : List (BitVec 64)) : Prop :=
  s.scopeTag = vcScopeNullifier s.schemaId blind s.scope ∧
  ∃ busSalt : List (BitVec 64), busSalt.length = 4 ∧
    s.busPortCommit = vcBusCommit s.busSchema
      (vcAttrLeaf s.schemaId s.issuerEpoch s.issuerPkDigest attrs blind) s.leafHolder s.effBudget s.effOps busSalt

/-- What the verifier checks of the credential part of a statement. -/
structure CredOk (s : Stmt) : Prop where
  pk : s.issuerPkDigest.length = 4
  scope : s.scope.length = 4
  tag : s.scopeTag.length = 4
  holder : s.leafHolder.length = 4
  bus : s.busPortCommit.length = 4
  salt : s.saltOff < 2 ^ itemOffBits

theorem list_of_getD (l : List (BitVec 64)) (n : Nat) (h : l.length = n) :
    ((List.range n).map fun j => l.getD j 0#64) = l := by
  subst h
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp [List.getD_eq_getElem?_getD, h2]

theorem credential_sound (z : Size) (s : Stmt) (hpub : Pub z s w) (hok : CredOk s)
    (I x y : Src) (n0 n1 m0 m1 m2 salt : Nat) :
    Sound T w (credential z I x y n0 n1 m0 m1 m2 salt) fun _ =>
      OutputsHold s [w n0, w n1, w m0, w m1, w m2, 0#64]
        (credBlind (fun p => B w I (s.saltOff + p)) (B w x) (B w y)) := by
  have reg : ∀ (k n : Nat) (f : Nat → BitVec 64), (s.regions z)[k]? = some (n, f) → ∀ (o m : Nat), o + m ≤ n →
      (vec (R z k + o) m).vals w = (List.range m).map fun j => f (o + j) := by
    intro k n f hr o m hm
    rw [vec_vals]
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.1 hj
    rw [Nat.add_assoc]; exact hpub.region k (o + j) (n, f) hr (by simp only; omega)
  unfold credential
  have hso : w (R z 8 + 2) = BitVec.ofNat 64 s.saltOff := by
    rw [hpub.region 8 2 _ rfl (show 2 < 3 by decide)]; rfl
  refine (window_sound (R z 8 + 2) 8 itemOffBits I (by decide)).bind fun S hS => ?_
  have hSB : ∀ p, p < 32 → B w S p = B w I (s.saltOff + p) := by
    intro p hp
    have : (2 : Nat) ^ itemOffBits < 2 ^ 64 := by decide
    rw [hS p (by omega), hso, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hok.salt this),
      Nat.mod_eq_of_lt hok.salt, Nat.add_comm]
  refine (pairs_sound S 4).bind fun sw hsw => ?_
  refine (pairs_sound x 4).bind fun kx hkx => ?_
  refine (pairs_sound y 4).bind fun ky hky => ?_
  refine (hash1_sound _ _).bind fun bl hbl => ?_
  refine (words_sound _ _).bind fun z0 hz => ?_
  have hz0 : w z0 = 0#64 := by
    have := (eqLin_sat_iff w _ _).1 (hz 0 (by decide) _ (List.mem_singleton_self _))
    rwa [eval_word, eval_zero] at this
  have hsalt : wordsBE (B w S) 4 = wordsBE (fun p => B w I (s.saltOff + p)) 4 := by
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.1 hj
    simp only [wordBE, packBytes, hSB _ (show 4 * (2 * j) < 32 by omega), hSB _ (show 4 * (2 * j) + 1 < 32 by omega),
      hSB _ (show 4 * (2 * j) + 2 < 32 by omega), hSB _ (show 4 * (2 * j) + 3 < 32 by omega),
      hSB _ (show 4 * (2 * j + 1) < 32 by omega), hSB _ (show 4 * (2 * j + 1) + 1 < 32 by omega),
      hSB _ (show 4 * (2 * j + 1) + 2 < 32 by omega), hSB _ (show 4 * (2 * j + 1) + 3 < 32 by omega)]
  have hblind : (bl.vals w).take 3 = credBlind (fun p => B w I (s.saltOff + p)) (B w x) (B w y) := by
    rw [hbl, WVec.vals_append, WVec.vals_append, hsw, hkx, hky, hsalt]; rfl
  refine (hash1_sound _ _).bind fun leaf hleaf => ?_
  refine (hash1_sound _ _).bind fun tag htag => ?_
  refine (liftM_sound (assertEqVec_sound w tag (vec (R z 34) 4))).bind fun _ e1 => ?_
  refine (hash1_sound _ _).bind fun bus hbus => ?_
  refine (liftM_sound (assertEqVec_sound w bus (vec (R z 37) 4))).weaken fun _ e2 => ?_
  have hbv : (WVec.mk (n := 3) (bl.words.take 3) (by simp [bl.len_eq])).vals w = (bl.vals w).take 3 := by
    simp [WVec.vals, List.map_take]
  have hattrs : (WVec.mk (n := 6) [⟨n0⟩, ⟨n1⟩, ⟨m0⟩, ⟨m1⟩, ⟨m2⟩, ⟨z0⟩] rfl).vals w =
      [w n0, w n1, w m0, w m1, w m2, 0#64] := by
    simp [WVec.vals, WWord.val, hz0]
  have r28 := reg 31 4  _ rfl 0 4 (by decide)
  have r29 := reg 32 2  _ rfl 0 2 (by decide)
  have r29' := reg 32 2  _ rfl 0 1 (by decide)
  have r30 := reg 33 4  _ rfl 0 4 (by decide)
  have r31 := reg 34 4 _ rfl 0 4 (by decide)
  have r32 := reg 35 4 _ rfl 0 4 (by decide)
  have r33 := reg 36 3 _ rfl 0 2 (by decide)
  have r33' := reg 36 3 _ rfl 2 1 (by decide)
  have r34 := reg 37 4 _ rfl 0 4 (by decide)
  simp only [Nat.add_zero, Nat.zero_add] at r28 r29 r29' r30 r31 r32 r33 r34
  rw [list_of_getD _ _ hok.pk] at r28
  rw [list_of_getD _ _ hok.scope] at r30
  rw [list_of_getD _ _ hok.tag] at r31
  rw [list_of_getD _ _ hok.holder] at r32
  rw [list_of_getD _ _ hok.bus] at r34
  have k29 : (List.range 2).map (fun j => if j = 0 then s.schemaId else s.issuerEpoch) = [s.schemaId, s.issuerEpoch] := rfl
  have k29' : (List.range 1).map (fun j => if j = 0 then s.schemaId else s.issuerEpoch) = [s.schemaId] := rfl
  have k33 : (List.range 2).map (fun j => if j = 0 then s.effBudget else if j = 1 then s.effOps else s.busSchema) =
    [s.effBudget, s.effOps] := rfl
  have k33' : (List.range 1).map (fun j => if 2 + j = 0 then s.effBudget else if 2 + j = 1 then s.effOps else s.busSchema) =
    [s.busSchema] := rfl
  rw [k29] at r29; rw [k29'] at r29'; rw [k33] at r33; rw [k33'] at r33'
  rw [WVec.vals_append, WVec.vals_append, WVec.vals_append, r29, r28, hattrs, hbv, hblind] at hleaf
  rw [WVec.vals_append, WVec.vals_append, r29', hbv, hblind, r30] at htag
  rw [WVec.vals_append, WVec.vals_append, WVec.vals_append, WVec.vals_append, r33', r32, r33, hleaf] at hbus
  rw [r31, htag] at e1
  rw [r34, hbus] at e2
  refine ⟨e1.symm, (vec salt 4).vals w, by simp, ?_⟩
  rw [← e2]
  simp only [vcBusCommit, vcBusWords, vcAttrLeaf, turboShake1Block32_eq_hash32Lo, List.append_assoc]

/-! ## The whole circuit -/

/-- What the verifier checks of a statement before it uses it; every clause is a finite check of public data, and none
reads anything but the policy, the request and the outputs. -/
structure StmtOk (z : Size) (s : Stmt) : Prop where
  form : FormOk z.b64 z.doc s.form s.head.length s.a true
  K : 1 ≤ z.doc.K
  xOff : s.xOff < 2 ^ offBits
  yOff : s.yOff < 2 ^ offBits
  slots : ∀ j, j < 2 ^ slotBits → s.slots j < 2 ^ offBits
  nums : ∀ k, k < docNums → (s.nums k).off < 2 ^ offBits ∧ (s.nums k).lo < 2 ^ 64 ∧ (s.nums k).hi < 2 ^ 64 ∧ (s.nums k).active ≤ 19
  item0 : ItemOk z (s.items 0)
  item1 : ItemOk z (s.items 1)
  cred : CredOk s

/-- The bytes hashed before the signed text: those outside the circuit, and the rest. -/
def Stmt.header (s : Stmt) : List UInt8 := stream s.pre (16 * s.a) ++ s.head

/-- What a trace holds of a credential: the padded document and claims, the lengths of the fillers and of the texts, and the numbers read. -/
structure Opening where
  doc : Nat → UInt8
  gaps : Nat → Nat
  len : Nat
  item : Nat → Nat → UInt8
  itemGaps : Nat → Nat → Nat
  itemLen : Nat → Nat
  n : Nat → BitVec 64
  m : Nat → BitVec 64

/-- The signed document. -/
def Opening.text (o : Opening) (z : Size) (s : Stmt) : List UInt8 := filledText z.doc s.form o.doc o.gaps o.len
/-- The hashed document of an opened claim. -/
def Opening.claim (o : Opening) (z : Size) (s : Stmt) (i : Nat) : List UInt8 :=
  filledText z.item (s.items i).form (o.item i) (o.itemGaps i) (o.itemLen i)
/-- The credential's blinding words. -/
def Opening.blind (o : Opening) (s : Stmt) (x y : List UInt8) : List (BitVec 64) :=
  credBlind (fun p => o.item 0 (s.saltOff + p)) (fun p => x.getD p 0) (fun p => y.getD p 0)
def Opening.attrs (o : Opening) : List (BitVec 64) := [o.n 0, o.n 1, o.m 0, o.m 1, o.m 2, 0#64]

/-- **What a trace establishes**: the signed message is the public header followed by the text of the form `s.form`, filled; `e` is its
digest; `x` and `y` are written in it; the claims are opened,
the numbers are in range, and the outputs are the credential's. -/
structure Holds (z : Size) (s : Stmt) (e x y : List UInt8) (o : Opening) : Prop where
  filled : Filled z.doc s.form o.doc o.gaps o.len
  digest : e = sha256 (s.header ++ encode z.b64 (o.text z s))
  hx : Written z.b64 x fun p => o.doc (s.xOff + p)
  hy : Written z.b64 y fun p => o.doc (s.yOff + p)
  nums : ∀ k, k < docNums → NumHolds (s.nums k) o.doc (o.m k)
  items : ∀ i, i < itemCount → ItemHolds z (s.items i) s.slots o.doc (o.item i) (o.itemGaps i) (o.itemLen i) (o.n i)
  outputs : OutputsHold s o.attrs (o.blind s x y)
  len : e.length = 32 ∧ x.length = 32 ∧ y.length = 32

theorem wordsBE_congr {f g : Nat → UInt8} (h : ∀ p, p < 32 → f p = g p) : wordsBE f 4 = wordsBE g 4 := by
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.1 hj
  simp only [wordBE, packBytes, h _ (show 4 * (2 * j) < 32 by omega), h _ (show 4 * (2 * j) + 1 < 32 by omega),
    h _ (show 4 * (2 * j) + 2 < 32 by omega), h _ (show 4 * (2 * j) + 3 < 32 by omega),
    h _ (show 4 * (2 * j + 1) < 32 by omega), h _ (show 4 * (2 * j + 1) + 1 < 32 by omega),
    h _ (show 4 * (2 * j + 1) + 2 < 32 by omega), h _ (show 4 * (2 * j + 1) + 3 < 32 by omega)]

set_option maxRecDepth 20000 in
theorem core_sound (z : Size) (s : Stmt) (hT0 : T[0]? = some (byteTable b64Val))
    (hT1 : T[1]? = some (byteTable digVal)) (hT2 : T[2]? = some (slotTable z)) (hT3 : T[3]? = some headTable) (hpub : Pub z s w)
    (hok : StmtOk z s) :
    Sound T w (core z) fun o => ∃ op, Holds z s (digest w o.doc.e) (key w o.x) (key w o.y) op := by
  unfold core
  refine (words_sound _ _).bind fun salt _ => ?_
  refine (words_sound _ _).bind fun macs _ => ?_
  have hH : ∀ (i : Nat) (hi : i < 8), u (w (R z 7 + i)) = (iterW s.pre s.a shaH0)[i] := by
    intro i hi
    rw [hpub.region 7 i _ rfl hi]
    simp only [u_ofNat, UInt32.ofNat_toNat, vget, hi, ↓reduceDIte]
  refine (readText_sound z.b64 z.doc (fun i => R z (1 + i)) (R z 7 + ·) true s.form s.pre s.head.length s.a hT0 hok.form hH
    fun k j rg hk hj => hpub.region (1 + k) j rg ?_ hj).bind fun t ⟨g, L, ht⟩ => ?_
  · have hlt : k < 5 := (List.getElem?_eq_some_iff.1 hk).1
    obtain h | h | h | h | h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    all_goals (subst h; exact hk)
  refine (emit_sound _).bind fun _ hm => ?_
  have hlit := litRows_sound _ _ _ (fun p => s.head[p]?) (isLit_of fun j hj => hpub.region 0 j _ rfl hj) hm
  have hhead : take (B w (at' t.msg (16 * z.doc.K))) s.head.length = s.head := by
    have hst := hok.form.hstart; have hK := hok.K
    apply list_ext_getD
    · exact length_take _ _
    · intro p hp
      rw [length_take] at hp
      have := hlit p (by omega) s.head[p] (List.getElem?_eq_getElem hp)
      rw [take_getD _ _ _ hp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some, ← this,
        B_at' _ _ _ _ (by omega), B_at' _ _ _ _ (by omega)]
  have w8 : ∀ j, j < 3 → w (R z 8 + j) = BitVec.ofNat 64 (if j = 0 then s.xOff else if j = 1 then s.yOff else s.saltOff) :=
    fun j hj => hpub.region 8 j _ rfl hj
  refine (field_sound z _ (R z 8) hT0 s.xOff (w8 0 (by decide)) hok.xOff).bind fun x hx => ?_
  refine (field_sound z _ (R z 8 + 1) hT0 s.yOff (w8 1 (by decide)) hok.yOff).bind fun y hy => ?_
  have num : ∀ k (hk : k < 3) (r d : Nat), (∀ j, j < 3 → w (r + j) = numWords (s.nums k) j) →
      (∀ j, j < 5 → w (d + j) = packMask (s.nums k).act j) →
      Sound T w (numIn (at' t.P z.doc.W) r d offBits) fun v => NumHolds (s.nums k) (B w (at' t.P z.doc.W)) (w v) :=
    fun k hk r d h1 h2 =>
      numIn_sound _ r d offBits _ hT1 (by decide) (hok.nums k hk).1 (hok.nums k hk).2.1 (hok.nums k hk).2.2.1 (hok.nums k hk).2.2.2 h1 h2
  refine (num 0 (by decide) _ _ (fun j hj => hpub.region 9 j _ rfl hj) (fun j hj => hpub.region 10 j _ rfl hj)).bind
    fun m0 h0 => ?_
  refine (num 1 (by decide) _ _ (fun j hj => hpub.region 11 j _ rfl hj) (fun j hj => hpub.region 12 j _ rfl hj)).bind
    fun m1 h1 => ?_
  refine (num 2 (by decide) _ _ (fun j hj => hpub.region 13 j _ rfl hj) (fun j hj => hpub.region 14 j _ rfl hj)).bind
    fun m2 h2 => ?_
  refine (words_sound _ _).bind fun iv hiv => ?_
  have hh : ∀ (j : Nat) (_ : j < 8), u (w (iv + j)) = shaH0[j] := by
    intro j hj
    have hr := (eqLin_sat_iff w _ _).1 (hiv j hj _ (List.mem_singleton_self _))
    rw [eval_word, h0L, eval_const] at hr
    rw [hr, u_ofNat, UInt32.ofNat_toNat]
    simp only [vget, hj, ↓reduceDIte]
  have hslot : ∀ j, j < 2 ^ slotBits → w (R z 6 + j) = BitVec.ofNat 64 (s.slots j) ∧ s.slots j < 2 ^ offBits :=
    fun j hj => ⟨hpub.region 6 j _ rfl hj, hok.slots j hj⟩
  have lt8 : ∀ i k rg, (itemRegions z i)[k]? = some rg → k < 8 := fun i k rg hk => (List.getElem?_eq_some_iff.1 hk).1
  have it0 : ∀ k j rg, (itemRegions z (s.items 0))[k]? = some rg → j < rg.1 → w (R z (15 + k) + j) = rg.2 j := by
    intro k j rg hk hj
    refine hpub.region (15 + k) j rg ?_ hj
    have hlt := lt8 _ _ _ hk
    obtain h | h | h | h | h | h | h | h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    all_goals (subst h; exact hk)
  have it1 : ∀ k j rg, (itemRegions z (s.items 1))[k]? = some rg → j < rg.1 → w (R z (23 + k) + j) = rg.2 j := by
    intro k j rg hk hj
    refine hpub.region (23 + k) j rg ?_ hj
    have hlt := lt8 _ _ _ hk
    obtain h | h | h | h | h | h | h | h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    all_goals (subst h; exact hk)
  refine (openItem_sound z _ iv 15 (s.items 0) s.slots hT0 hT1 hT2 hT3 hok.item0 hh hslot it0).bind fun i0 ⟨g0, L0, hi0⟩ => ?_
  refine (openItem_sound z _ iv 23 (s.items 1) s.slots hT0 hT1 hT2 hT3 hok.item1 hh hslot it1).bind fun i1 ⟨g1, L1, hi1⟩ => ?_
  refine (credential_sound z s hpub hok.cred _ x y _ _ _ _ _ _).bind fun _ hc => Sound.pure ?_
  refine ⟨⟨B w (at' t.P z.doc.W), g, L, fun i => if i = 0 then B w (at' i0.text.P z.item.W) else B w (at' i1.text.P z.item.W),
    fun i => if i = 0 then g0 else g1, fun i => if i = 0 then L0 else L1, fun i => if i = 0 then w i0.num else w i1.num,
    fun k => if k = 0 then w m0 else if k = 1 then w m1 else w m2⟩, ht.filled, ?_, hx, hy, ?_, ?_, ?_,
    length_take _ _, length_take _ _, length_take _ _⟩
  · rw [ht.digest, hhead, Stmt.header, List.append_assoc]; rfl
  · intro k hk
    obtain h | h | h : k = 0 ∨ k = 1 ∨ k = 2 := by unfold docNums at hk; omega
    · subst h; exact h0
    · subst h; exact h1
    · subst h; exact h2
  · intro k hk
    obtain h | h : k = 0 ∨ k = 1 := by unfold itemCount at hk; omega
    · subst h; exact hi0
    · subst h; exact hi1
  · have hb : credBlind (fun p => B w (at' i0.text.P z.item.W) (s.saltOff + p)) (fun p => (key w x).getD p 0) (fun p => (key w y).getD p 0) =
        credBlind (fun p => B w (at' i0.text.P z.item.W) (s.saltOff + p)) (B w x) (B w y) := by
      unfold credBlind
      rw [wordsBE_congr (f := fun p => (key w x).getD p 0) (g := B w x) fun p hp => take_getD _ _ _ hp,
        wordsBE_congr (f := fun p => (key w y).getD p 0) (g := B w y) fun p hp => take_getD _ _ _ hp]
    show OutputsHold s _ (credBlind _ _ _)
    rw [show (fun p => (if (0 : Nat) = 0 then B w (at' i0.text.P z.item.W) else B w (at' i1.text.P z.item.W)) (s.saltOff + p)) =
      fun p => B w (at' i0.text.P z.item.W) (s.saltOff + p) from rfl, hb]
    exact hc

end

#assert_std_axioms digits_lt_pow NumHolds.decimal_bounds tooth_decimal_wrap numIn_sound openItem_sound core_sound

end PanZk.Passkey.StandardVc
