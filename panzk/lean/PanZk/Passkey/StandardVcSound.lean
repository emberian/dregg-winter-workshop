import PanZk.Passkey.StandardVc

/-!
# What the credential circuit establishes

`core_sound`: on a trace whose first words are the public words of a statement `s`
(`Stmt.regions`), the constraints of `core z` give `Holds z s w o`: the documents, digests, places,
numbers, keys and outputs described in `PanZk.Passkey.StandardVc`, read off the trace as byte strings.

`Fits l doc` says a document agrees with a template at its literal bytes.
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

/-- A document agrees with a template: its length, its literal bytes, and plain bytes where marked. -/
structure Fits (l : Lits) (plain : Nat → Bool) (doc : List UInt8) : Prop where
  lit : ∀ p, p < doc.length → ∀ v, l p = some v → doc.getD p 0 = v
  plain : ∀ p, p < doc.length → plain p = true → Plain (doc.getD p 0)

/-- A number read from a document lies in its range. -/
def NumHolds (n : Num) (doc : Nat → UInt8) (v : BitVec 64) : Prop :=
  (∀ p, p < 20 → n.act p = true → 48 ≤ (doc (n.off + p)).toNat ∧ (doc (n.off + p)).toNat ≤ 57) ∧
  v.toNat = digits n.act (fun p => doc (n.off + p)) 20 % 2 ^ 64 ∧ n.lo ≤ v.toNat ∧ v.toNat ≤ n.hi

/-- What the verifier checks of a template before it uses it: `L` is the document's length, and in a base64url
text the capacity past it is pinned to zero. -/
structure LenOk (b64 : Bool) (l : Lits) (text L Q : Nat) : Prop where
  text : text = textLen b64 L
  cap : L ≤ 12 * Q
  zero : b64 = true → ∀ p, L ≤ p → p < 12 * Q → l p = some 0

/-! ## The gadgets of the circuit -/

section
variable {T : Tables} {w : Nat → BitVec 64}

theorem decode_sound (b64 : Bool) (X : Src) (act Q L text : Nat) (l : Lits)
    (hT : T[0]? = some (byteTable b64Val)) (hL : LenOk b64 l text L Q)
    (hact : b64 = true → IsMask w (at' act (4 * Q)) (fun p => decide (p < text)) (4 * Q)) :
    Sound T w (decode b64 X act Q) fun J =>
      (∀ p, p < 12 * Q → ∀ v, l p = some v → B w J p = v) → encode b64 (take (B w J) L) = take (B w X) text := by
  unfold decode
  cases hb : b64 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Sound.pure fun _ => ?_
    have := hL.text
    simp only [hb, textLen, Bool.false_eq_true, ↓reduceIte] at this
    simp [encode, this]
  | true =>
    simp only [↓reduceIte]
    refine (gate_sound X _ 65 _ _ (hact hb).lin).bind fun C hC => ?_
    refine (b64Dec_sound C (4 * Q) hT).weaken fun J hJ hl => ?_
    have ht := hL.text
    simp only [hb, textLen, ↓reduceIte] at ht
    have hcap := hL.cap
    have g := base64url_groups (4 * Q) L (B w C) (B w J) (by omega)
      (fun p h1 h2 => hl p (by omega) 0 (hL.zero hb p h1 (by omega))) hJ
    simp only [encode, ↓reduceIte, g, ht]
    refine take_congr fun p hp => ?_
    rw [hC p (by omega), ite_eq_left (by simp [ht]; omega)]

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
    have hz : D.val w 8 = 0#64 := by
      have := (eqLin_sat_iff w _ _).1 (h0 _ (List.mem_singleton_self _))
      rwa [eval_src_id, eval_zero] at this
    have g := base64url_groups 11 32 (B w C) (B w D) (by omega) (fun p h1 h2 => by
      have : p / 4 = 8 := by omega
      rw [B, this, hz]
      exact beByte_zero _ (Nat.mod_lt _ (by decide))) hD
    simp only [Written, encode, ↓reduceIte, key, g]
    refine take_congr fun p hp => ?_
    rw [hC p (by omega), ite_eq_left (by simp; omega), hV p (by omega), hov, Nat.add_comm]

theorem numIn_sound (X : Src) (r d bits : Nat) (n : Num) (hT : T[1]? = some (byteTable digVal))
    (hbits : bits ≤ 64) (hoff : n.off < 2 ^ bits) (hlo : n.lo < 2 ^ 64) (hhi : n.hi < 2 ^ 64)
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
    rw [hv.2, show 4 * 5 = 20 from rfl, this 20 (Nat.le_refl _)]

/-! ## An opened claim -/

/-- A claim was opened: a disclosure that fits its template, whose digest the document holds at one of
the digest places, and whose number is in range. -/
def ItemHolds (z : Size) (i : Item) (slots : Nat → Nat) (doc : Nat → UInt8) (item : Nat → UInt8) (L : Nat)
    (v : BitVec 64) : Prop :=
  Fits i.lits i.plain (take item L) ∧
  (∃ k, k < 2 ^ slotBits ∧
    Written z.b64 (sha256 (encode z.b64 (take item L))) fun p => doc (slots k + p)) ∧
  NumHolds i.num item v

theorem fits_of (l : Lits) (plain : Nat → Bool) (f : Nat → UInt8) (m L : Nat) (hL : L ≤ m)
    (h1 : ∀ p, p < m → ∀ v, l p = some v → f p = v) (h2 : ∀ p, p < m → plain p = true → Plain (f p)) :
    Fits l plain (take f L) := by
  constructor
  · intro p hp v hv
    rw [length_take] at hp
    rw [take_getD _ _ _ hp]; exact h1 p (by omega) v hv
  · intro p hp hv
    rw [length_take] at hp
    rw [take_getD _ _ _ hp]; exact h2 p (by omega) hv

/-- What the verifier checks of an opened claim's statement. -/
structure ItemOk (z : Size) (i : Item) (L : Nat) : Prop where
  len : LenOk z.b64 i.lits i.len L z.Qi
  /-- The padded text fits the blocks. -/
  blocks : blocksOf i.len ≤ z.Ki
  text : 4 * z.nci ≤ 64 * z.Ki
  off : i.num.off < 2 ^ itemOffBits
  lo : i.num.lo < 2 ^ 64
  hi : i.num.hi < 2 ^ 64

theorem hash_len (M K len : Nat) (S : Nat → Nat) (hv : Nat → Nat) (hlen : blocksOf len ≤ K)
    (hh : ∀ (i : Nat) (_ : i < 8), u (w (hv i)) = shaH0[i])
    (hS : ∀ j, j < K → w (S j) = oneHot (blocksOf len - 1) j)
    (hpad : ∀ p, len ≤ p → p < 64 * blocksOf len → B w (at' M (16 * K)) p = padByte len (blocksOf len) p) :
    Sound T w (hashSel hv M K S) fun e => ∀ p, p < 32 →
      beByte (u (w (e + p / 4))) (p % 4) = (sha256 (take (B w (at' M (16 * K))) len)).getD p 0 := by
  have hb : blocksOf len = blocksOf len - 1 + 1 := by unfold blocksOf; omega
  refine (hashSel_sound hv M K (blocksOf len - 1) S shaH0 hh (by omega) hS).weaken fun e he p hp => ?_
  have hs := sha256_of_stream (fun j => u (w (M + j))) len (blocksOf len) rfl (by
    intro p h1 h2
    rw [stream_getD _ _ _ (by omega), ← B_at' w M (16 * K) p (by omega)]
    exact hpad p h1 h2)
  have ht : (stream (fun j => u (w (M + j))) (16 * blocksOf len)).take len = take (B w (at' M (16 * K))) len := by
    apply list_ext_getD
    · rw [List.length_take, length_stream, length_take]; unfold blocksOf; omega
    · intro p hp
      rw [List.length_take, length_stream] at hp
      rw [getD_take _ _ _ (by omega), stream_getD _ _ _ (by omega), take_getD _ _ _ (by omega),
        B_at' _ _ _ _ (by unfold blocksOf at *; omega)]
  rw [ht] at hs
  rw [hs, digestBytes_getD _ _ hp, he _ (by omega), ← hb]
  simp [vget, show p / 4 < 8 by omega]

set_option maxRecDepth 20000 in
theorem openItem_sound (z : Size) (J : Src) (h0 r : Nat) (i : Item) (L : Nat) (slots : Nat → Nat)
    (hT0 : T[0]? = some (byteTable b64Val)) (hT1 : T[1]? = some (byteTable digVal))
    (hT2 : T[2]? = some (slotTable z)) (hok : ItemOk z i L)
    (hh : ∀ (j : Nat) (_ : j < 8), u (w (h0 + j)) = shaH0[j])
    (hslot : ∀ j, j < 2 ^ slotBits → w (R z 5 + j) = BitVec.ofNat 64 (slots j) ∧ slots j < 2 ^ offBits)
    (hreg : ∀ k j rg, (itemRegions z i)[k]? = some rg → j < rg.1 → w (R z (r + k) + j) = rg.2 j) :
    Sound T w (openItem z J h0 r) fun o =>
      ItemHolds z i slots (B w J) (B w o.bytes) L (w o.num) := by
  unfold openItem
  refine (words_sound _ _).bind fun M _ => ?_
  refine (emit_sound _).bind fun _ hm => ?_
  have hlit := litRows_sound _ _ _ i.msgLits (isLit_of fun j hj => hreg 0 j _ rfl hj) hm
  have hmsg : ∀ p, i.len ≤ p → p < 64 * blocksOf i.len →
      B w (at' M (16 * z.Ki)) p = padByte i.len (blocksOf i.len) p := fun p h1 h2 =>
    hlit p (by have := hok.blocks; omega) _ (by unfold Item.msgLits; rw [ite_eq_right (by omega), ite_eq_left h2])
  have hS : ∀ j, j < z.Ki → w (R z (r + 1) + j) = oneHot (blocksOf i.len - 1) j := fun j hj =>
    hreg 1 j (z.Ki, oneHot (blocksOf i.len - 1)) rfl hj
  have hash := hash_len (T := T) (w := w) M z.Ki i.len (fun j => R z (r + 1) + j) (fun j => h0 + j) hok.blocks hh hS hmsg
  refine hash.bind fun e he => ?_
  refine (decode_sound z.b64 _ _ z.Qi L i.len i.lits hT0 hok.len fun hb => isMask_of fun j hj =>
    hreg 2 j _ rfl (by simpa [Size.nci, hb] using hj)).bind fun I hI => ?_
  refine (emit_sound _).bind fun _ hl => ?_
  have hIl := litRows_sound _ _ _ i.lits (isLit_of fun j hj => hreg 3 j _ rfl hj) hl
  refine (plainCheck_sound I _ z.Wi i.plain (isMask_of fun j hj => hreg 4 j _ rfl hj)).bind fun _ hp => ?_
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
  refine (field_sound z J (p + 1) hT0 _ hv0 hs2).bind fun D hD => ?_
  refine (emit_sound _).bind fun _ heq => ?_
  refine (numIn_sound I _ _ _ i.num hT1 (by decide) hok.off hok.lo hok.hi
    (fun j hj => hreg 5 j _ rfl hj) (fun j hj => hreg 6 j _ rfl hj)).bind fun v hn => Sound.pure ?_
  have hcap : L ≤ 4 * z.Wi := by have := hok.len.cap; unfold Size.Wi; omega
  refine ⟨fits_of _ _ _ _ _ hcap hIl hp, ⟨(w p).toNat, haddr, ?_⟩, hn⟩
  have hdig : key w D = sha256 (encode z.b64 (take (B w I) L)) := by
    have hlen32 : ∀ m, (sha256 m).length = 32 := fun m => by rw [sha256, length_digestBytes]
    rw [hI (fun p hp v hv => hIl p (by unfold Size.Wi; omega) v hv)]
    apply list_ext_getD
    · rw [key, length_take, hlen32]
    · intro q hq
      rw [key, length_take] at hq
      have hmt : take (B w (at' M z.nci)) i.len = take (B w (at' M (16 * z.Ki))) i.len := by
        have ht := hok.len.text; have hc := hok.len.cap; have hx := hok.text
        refine take_congr fun p hp => ?_
        have : p < 4 * z.nci := by
          rw [ht, textLen] at hp
          unfold Size.nci
          cases hb : z.b64 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hp ⊢ <;> omega
        rw [B_at' _ _ _ _ this, B_at' _ _ _ _ (by omega)]
      rw [hmt, ← he q hq, key, take_getD _ _ _ hq, B]
      have hr := andRow_eq (heq (.row _) (List.mem_map.2 ⟨q / 4, List.mem_range.2 (by omega), rfl⟩))
      refine beByte_u_congr (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) fun i hi => ?_
      have hbit := congrArg (fun z => BitVec.getLsbD z (8 * (3 - q % 4) + i)) hr
      simp only [eval_zero, eval_xor, eval_src_id, eval_word, eval_const, BitVec.getLsbD_zero, BitVec.getLsbD_and,
        BitVec.getLsbD_xor] at hbit
      have hone : (0xFFFFFFFF#64).getLsbD (8 * (3 - q % 4) + i) = true := by
        rw [show (0xFFFFFFFF#64) = BitVec.ofNat 64 (2 ^ 32 - 1) from rfl, BitVec.getLsbD_ofNat,
          Nat.testBit_two_pow_sub_one, decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
      rw [hone, Bool.and_true] at hbit
      unfold wbit
      revert hbit
      cases (D.val w (q / 4)).getLsbD (8 * (3 - q % 4) + i) <;>
        cases (w (e + q / 4)).getLsbD (8 * (3 - q % 4) + i) <;> simp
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
  have hso : w (R z 7 + 3) = BitVec.ofNat 64 s.saltOff := by
    rw [hpub.region 7 3 _ rfl (show 3 < 4 by decide)]; rfl
  refine (window_sound (R z 7 + 3) 8 itemOffBits I (by decide)).bind fun S hS => ?_
  have hSB : ∀ p, p < 32 → B w S p = B w I (s.saltOff + p) := by
    intro p hp
    have : (2 : Nat) ^ itemOffBits < 2 ^ 64 := by decide
    rw [hS p (by omega), hso, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hok.salt this),
      Nat.mod_eq_of_lt hok.salt, Nat.add_comm]
  refine (pairs_sound S 4).bind fun sw hsw => ?_
  refine (pairs_sound x 4).bind fun kx hkx => ?_
  refine (pairs_sound y 4).bind fun ky hky => ?_
  refine (hash1_sound _ _).bind fun bl hbl => ?_
  refine (words_sound _ _).bind fun zero hz => ?_
  have hz0 : w zero = 0#64 := by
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
  refine (liftM_sound (assertEqVec_sound w tag (vec (R z 31) 4))).bind fun _ e1 => ?_
  refine (hash1_sound _ _).bind fun bus hbus => ?_
  refine (liftM_sound (assertEqVec_sound w bus (vec (R z 34) 4))).weaken fun _ e2 => ?_
  have hbv : (WVec.mk (n := 3) (bl.words.take 3) (by simp [bl.len_eq])).vals w = (bl.vals w).take 3 := by
    simp [WVec.vals, List.map_take]
  have hattrs : (WVec.mk (n := 6) [⟨n0⟩, ⟨n1⟩, ⟨m0⟩, ⟨m1⟩, ⟨m2⟩, ⟨zero⟩] rfl).vals w =
      [w n0, w n1, w m0, w m1, w m2, 0#64] := by
    simp [WVec.vals, WWord.val, hz0]
  have r28 := reg 28 4 _ rfl 0 4 (by decide)
  have r29 := reg 29 2 _ rfl 0 2 (by decide)
  have r29' := reg 29 2 _ rfl 0 1 (by decide)
  have r30 := reg 30 4 _ rfl 0 4 (by decide)
  have r31 := reg 31 4 _ rfl 0 4 (by decide)
  have r32 := reg 32 4 _ rfl 0 4 (by decide)
  have r33 := reg 33 3 _ rfl 0 2 (by decide)
  have r33' := reg 33 3 _ rfl 2 1 (by decide)
  have r34 := reg 34 4 _ rfl 0 4 (by decide)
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

/-- What the verifier checks of a statement before it uses it; every clause is a finite check of public data. -/
structure StmtOk (z : Size) (s : Stmt) (L L0 L1 : Nat) : Prop where
  start : s.start < 64
  doc : LenOk z.b64 s.lits s.textLen L z.Q
  blocks : blocksOf (64 * s.a + s.msgLen) - s.a ≤ z.K
  text : 4 * z.nc + 64 ≤ 64 * z.K
  xOff : s.xOff < 2 ^ offBits
  yOff : s.yOff < 2 ^ offBits
  slots : ∀ j, j < 2 ^ slotBits → s.slots j < 2 ^ offBits
  nums : ∀ k, k < docNums → (s.nums k).off < 2 ^ offBits ∧ (s.nums k).lo < 2 ^ 64 ∧ (s.nums k).hi < 2 ^ 64
  item0 : ItemOk z (s.items 0) L0
  item1 : ItemOk z (s.items 1) L1
  cred : CredOk s

/-- The bytes hashed outside the circuit, and the literal bytes before the signed text. -/
def Stmt.header (s : Stmt) : List UInt8 := stream s.pre (16 * s.a) ++ take s.head s.start

/-- **What a trace establishes**: the signed message is the public header followed by the text of a document
`doc` that fits the template; `e` is its digest; `x` and `y` are written in `doc`; the claims are opened,
the numbers are in range, and the outputs are the credential's. -/
structure Holds (z : Size) (s : Stmt) (e x y : List UInt8) : Prop where
  ex : ∃ (doc item0 item1 : Nat → UInt8) (L L0 L1 : Nat) (n0 n1 m0 m1 m2 : BitVec 64),
    e = sha256 (s.header ++ encode z.b64 (take doc L)) ∧
    (encode z.b64 (take doc L)).length = s.textLen ∧
    Fits s.lits s.plain (take doc L) ∧
    Written z.b64 x (fun p => doc (s.xOff + p)) ∧ Written z.b64 y (fun p => doc (s.yOff + p)) ∧
    NumHolds (s.nums 0) doc m0 ∧ NumHolds (s.nums 1) doc m1 ∧ NumHolds (s.nums 2) doc m2 ∧
    ItemHolds z (s.items 0) s.slots doc item0 L0 n0 ∧ ItemHolds z (s.items 1) s.slots doc item1 L1 n1 ∧
    OutputsHold s [n0, n1, m0, m1, m2, 0#64]
      (credBlind (fun p => item0 (s.saltOff + p)) (fun p => x.getD p 0) (fun p => y.getD p 0))
  len : e.length = 32 ∧ x.length = 32 ∧ y.length = 32

theorem wordsBE_congr {f g : Nat → UInt8} (h : ∀ p, p < 32 → f p = g p) : wordsBE f 4 = wordsBE g 4 := by
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.1 hj
  simp only [wordBE, packBytes, h _ (show 4 * (2 * j) < 32 by omega), h _ (show 4 * (2 * j) + 1 < 32 by omega),
    h _ (show 4 * (2 * j) + 2 < 32 by omega), h _ (show 4 * (2 * j) + 3 < 32 by omega),
    h _ (show 4 * (2 * j + 1) < 32 by omega), h _ (show 4 * (2 * j + 1) + 1 < 32 by omega),
    h _ (show 4 * (2 * j + 1) + 2 < 32 by omega), h _ (show 4 * (2 * j + 1) + 3 < 32 by omega)]

/-- The thirty-two bytes eight consecutive words hold. -/
def digest (w : Nat → BitVec 64) (b : Nat) : List UInt8 := take (B w (at' b 8)) 32

set_option maxRecDepth 20000 in
theorem core_sound (z : Size) (s : Stmt) (L L0 L1 : Nat) (hT0 : T[0]? = some (byteTable b64Val))
    (hT1 : T[1]? = some (byteTable digVal)) (hT2 : T[2]? = some (slotTable z)) (hpub : Pub z s w)
    (hok : StmtOk z s L L0 L1) :
    Sound T w (core z) fun o => Holds z s (digest w o.e) (key w o.x) (key w o.y) := by
  have b64le : (2 : Nat) ^ offBits < 2 ^ 64 := by decide
  unfold core
  refine (words_sound _ _).bind fun M _ => ?_
  refine (words_sound _ _).bind fun salt _ => ?_
  refine (words_sound _ _).bind fun macs _ => ?_
  refine (emit_sound _).bind fun _ hm => ?_
  have hlit := litRows_sound _ _ _ s.msgLits (isLit_of fun j hj => hpub.region 0 j _ rfl hj) hm
  -- the message's blocks
  have hbl : s.a + (blocksOf (64 * s.a + s.msgLen) - s.a) = (64 * s.a + s.msgLen + 8) / 64 + 1 := by
    unfold blocksOf; omega
  have hn1 : blocksOf (64 * s.a + s.msgLen) - s.a - 1 + 1 = blocksOf (64 * s.a + s.msgLen) - s.a := by
    unfold blocksOf; omega
  have hblocks := hok.blocks
  have hH : ∀ (i : Nat) (hi : i < 8), u (w (R z 6 + i)) = (iterW s.pre s.a shaH0)[i] := by
    intro i hi
    rw [hpub.region 6 i _ rfl hi]
    simp only [u_ofNat, UInt32.ofNat_toNat, vget, hi, ↓reduceDIte]
  have hS : ∀ j, j < z.K → w (R z 1 + j) = oneHot (blocksOf (64 * s.a + s.msgLen) - s.a - 1) j := fun j hj =>
    hpub.region 1 j (z.K, oneHot (blocksOf (64 * s.a + s.msgLen) - s.a - 1)) rfl hj
  have hash := hashSel_sound (T := T) (w := w) (fun j => R z 6 + j) M z.K (blocksOf (64 * s.a + s.msgLen) - s.a - 1)
    (fun j => R z 1 + j) (iterW s.pre s.a shaH0) hH (by omega) hS
  refine hash.bind fun e he => ?_
  have hpad : ∀ p, s.msgLen ≤ p → p < 64 * (blocksOf (64 * s.a + s.msgLen) - s.a) →
      (stream (fun j => u (w (M + j))) (16 * (blocksOf (64 * s.a + s.msgLen) - s.a))).getD p 0 =
        padByte (64 * s.a + s.msgLen) (s.a + (blocksOf (64 * s.a + s.msgLen) - s.a)) (64 * s.a + p) := by
    intro p h1 h2
    rw [stream_getD _ _ _ (by omega), ← B_at' w M (16 * z.K) p (by omega),
      show s.a + (blocksOf (64 * s.a + s.msgLen) - s.a) = blocksOf (64 * s.a + s.msgLen) by unfold blocksOf; omega]
    refine hlit p (by omega) _ ?_
    have : s.start ≤ s.msgLen := by unfold Stmt.msgLen; omega
    unfold Stmt.msgLits
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
  have hsha := sha256_midstate s.pre (fun j => u (w (M + j))) s.a (blocksOf (64 * s.a + s.msgLen) - s.a) s.msgLen hbl hpad
  -- the signed text
  have w7 : ∀ j, j < 4 → w (R z 7 + j) = BitVec.ofNat 64 (if j = 0 then s.start else if j = 1 then s.xOff
      else if j = 2 then s.yOff else s.saltOff) := fun j hj => hpub.region 7 j _ rfl hj
  have hstart : (w (R z 7)).toNat % 2 ^ 6 = s.start := by
    have h0 := w7 0 (by decide)
    rw [Nat.add_zero] at h0
    have := hok.start
    rw [h0]; simp only [↓reduceIte, BitVec.toNat_ofNat]; omega
  refine (window_sound (R z 7) z.nc 6 _ (by decide)).bind fun X hX => ?_
  refine (decode_sound z.b64 X _ z.Q L s.textLen s.lits hT0 hok.doc fun hb => isMask_of fun j hj =>
    hpub.region 2 j _ rfl (by simpa [Size.nc, hb] using hj)).bind fun J hJ => ?_
  refine (emit_sound _).bind fun _ hl => ?_
  have hJl := litRows_sound _ _ _ s.lits (isLit_of fun j hj => hpub.region 3 j _ rfl hj) hl
  refine (plainCheck_sound J _ z.W s.plain (isMask_of fun j hj => hpub.region 4 j _ rfl hj)).bind fun _ hp => ?_
  have fact7 : ∀ j v, j < 4 → w (R z 7 + j) = BitVec.ofNat 64 v → True := fun _ _ _ _ => trivial
  refine (field_sound z J (R z 7 + 1) hT0 s.xOff (w7 1 (by decide)) hok.xOff).bind fun x hx => ?_
  refine (field_sound z J (R z 7 + 2) hT0 s.yOff (w7 2 (by decide)) hok.yOff).bind fun y hy => ?_
  have num : ∀ k (hk : k < 3) (r d : Nat), (∀ j, j < 3 → w (r + j) = numWords (s.nums k) j) →
      (∀ j, j < 5 → w (d + j) = packMask (s.nums k).act j) →
      Sound T w (numIn J r d offBits) fun v => NumHolds (s.nums k) (B w J) (w v) := fun k hk r d h1 h2 =>
    numIn_sound J r d offBits _ hT1 (by decide) (hok.nums k hk).1 (hok.nums k hk).2.1 (hok.nums k hk).2.2 h1 h2
  refine (num 0 (by decide) _ _ (fun j hj => hpub.region 8 j _ rfl hj) (fun j hj => hpub.region 9 j _ rfl hj)).bind
    fun m0 h0 => ?_
  refine (num 1 (by decide) _ _ (fun j hj => hpub.region 10 j _ rfl hj) (fun j hj => hpub.region 11 j _ rfl hj)).bind
    fun m1 h1 => ?_
  refine (num 2 (by decide) _ _ (fun j hj => hpub.region 12 j _ rfl hj) (fun j hj => hpub.region 13 j _ rfl hj)).bind
    fun m2 h2 => ?_
  refine (words_sound _ _).bind fun iv hiv => ?_
  have hh : ∀ (j : Nat) (_ : j < 8), u (w (iv + j)) = shaH0[j] := by
    intro j hj
    have hr := (eqLin_sat_iff w _ _).1 (hiv j hj _ (List.mem_singleton_self _))
    rw [eval_word, h0L, eval_const] at hr
    rw [hr, u_ofNat, UInt32.ofNat_toNat]
    simp only [vget, hj, ↓reduceDIte]
  have hslot : ∀ j, j < 2 ^ slotBits → w (R z 5 + j) = BitVec.ofNat 64 (s.slots j) ∧ s.slots j < 2 ^ offBits :=
    fun j hj => ⟨hpub.region 5 j _ rfl hj, hok.slots j hj⟩
  have it0 : ∀ k j rg, (itemRegions z (s.items 0))[k]? = some rg → j < rg.1 → w (R z (14 + k) + j) = rg.2 j := by
    intro k j rg hk hj
    refine hpub.region (14 + k) j rg ?_ hj
    have hlt : k < 7 := by
      apply Nat.lt_of_not_le; intro h
      rw [List.getElem?_eq_none (by simpa [itemRegions] using h)] at hk; cases hk
    obtain h | h | h | h | h | h | h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    all_goals (subst h; exact hk)
  have it1 : ∀ k j rg, (itemRegions z (s.items 1))[k]? = some rg → j < rg.1 → w (R z (21 + k) + j) = rg.2 j := by
    intro k j rg hk hj
    refine hpub.region (21 + k) j rg ?_ hj
    have hlt : k < 7 := by
      apply Nat.lt_of_not_le; intro h
      rw [List.getElem?_eq_none (by simpa [itemRegions] using h)] at hk; cases hk
    obtain h | h | h | h | h | h | h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    all_goals (subst h; exact hk)
  refine (openItem_sound z J iv 14 (s.items 0) L0 s.slots hT0 hT1 hT2 hok.item0 hh hslot it0).bind fun i0 hi0 => ?_
  refine (openItem_sound z J iv 21 (s.items 1) L1 s.slots hT0 hT1 hT2 hok.item1 hh hslot it1).bind fun i1 hi1 => ?_
  refine (credential_sound z s hpub hok.cred _ x y _ _ _ _ _ _).bind fun _ hc => Sound.pure ?_
  -- the digest
  have hcapQ := hok.doc.cap
  have htext := hok.doc.text
  have hEnc := hJ fun p hp v hv => hJl p (by unfold Size.W; omega) v hv
  have hnc : s.textLen ≤ 4 * z.nc := by
    rw [htext, textLen]; unfold Size.nc
    cases z.b64 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hKt := hok.text
  have hst := hok.start
  have hmsg : (stream (fun j => u (w (M + j))) (16 * (blocksOf (64 * s.a + s.msgLen) - s.a))).take s.msgLen =
      take s.head s.start ++ encode z.b64 (take (B w J) L) := by
    have hle : s.msgLen ≤ 64 * (blocksOf (64 * s.a + s.msgLen) - s.a) := by unfold blocksOf; omega
    rw [stream_eq_take, take_take _ _ _ (by omega), hEnc, Stmt.msgLen, take_add]
    have hB : ∀ p, p < 64 * (blocksOf (64 * s.a + s.msgLen) - s.a) →
        B w (at' M (16 * (blocksOf (64 * s.a + s.msgLen) - s.a))) p = B w (at' M (16 * z.K)) p := fun p hp => by
      rw [B_at' _ _ _ _ (by omega), B_at' _ _ _ _ (by omega)]
    unfold Stmt.msgLen at hle hB
    congr 1
    · refine take_congr fun p hp => ?_
      rw [hB p (by omega)]
      exact hlit p (by omega) _ (by unfold Stmt.msgLits; rw [ite_eq_left hp])
    · refine take_congr fun p hp => ?_
      rw [hB _ (by omega), hX p (by omega), hstart, Nat.add_comm]
  have hdig : digest w e = sha256 (s.header ++ encode z.b64 (take (B w J) L)) := by
    rw [Stmt.header, List.append_assoc, ← hmsg, hsha]
    apply list_ext_getD
    · rw [digest, length_take, length_digestBytes]
    · intro p hp
      rw [digest, length_take] at hp
      rw [digest, take_getD _ _ _ hp, B_at' _ _ _ _ (by omega), digestBytes_getD _ _ hp, he _ (by omega), hn1]
      simp [vget, show p / 4 < 8 by omega]
  have hcap : L ≤ 4 * z.W := by unfold Size.W; omega
  refine ⟨⟨B w J, B w i0.bytes, B w i1.bytes, L, L0, L1, w i0.num, w i1.num, w m0, w m1, w m2, hdig, ?_,
    fits_of _ _ _ _ _ hcap hJl hp, hx, hy, h0, h1, h2, hi0, hi1, ?_⟩, ?_⟩
  · rw [hEnc, length_take]
  · have hb : credBlind (fun p => B w i0.bytes (s.saltOff + p)) (fun p => (key w x).getD p 0) (fun p => (key w y).getD p 0) =
        credBlind (fun p => B w i0.bytes (s.saltOff + p)) (B w x) (B w y) := by
      unfold credBlind
      rw [wordsBE_congr (f := fun p => (key w x).getD p 0) (g := B w x) fun p hp => take_getD _ _ _ hp,
        wordsBE_congr (f := fun p => (key w y).getD p 0) (g := B w y) fun p hp => take_getD _ _ _ hp]
    rw [hb]; exact hc
  · exact ⟨length_take _ _, length_take _ _, length_take _ _⟩

end

#assert_std_axioms core_sound

end PanZk.Passkey.StandardVc
