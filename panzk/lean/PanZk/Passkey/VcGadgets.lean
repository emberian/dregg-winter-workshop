import PanZk.Passkey.Sha256ArxChain
import PanZk.Authmesh.UniformBlindVcSlabEmit

/-!
# Gadgets for circuits that read a signed credential

`PanZk.Passkey.StandardVc` reads credentials an issuer signed without knowing of this system: a
JWT payload in base64url, or a CBOR object, hashed by SHA-256. This module has what both need, over
byte streams held four bytes to a word, big-endian, as SHA-256 reads them.

* `G`, a builder that allocates words and collects constraints (`Con`: AND rows, multiplication
  rows, table reads, SHA-256 compressions, Keccak permutations). `Sound T w m P`: whenever the constraints `m` emits hold
  on `w`, `P` holds of what it returns. `liftM` takes any `SlabM` gadget with its theorem.
* `Src`, a byte stream: word `j` of it is a word of the trace, or zero. `B w X p` is its byte `p`.
* `window o K W X`: the `4 W` bytes from offset `w o mod 2^K`, secret or public (`window_sound`), in
  `K` rounds that shrink with the offset still to be applied.
* `gate`: bytes outside a public mask replaced by a constant.
* `b64Dec`: base64url decoded through a public table (`b64Dec_sound`: the characters are
  `base64url` of the bytes).
* `number`: the decimal digits a public mask marks, as a 64-bit word (`number_sound`).
* `plainCheck`: marked bytes are printable ASCII other than `"` and `\`, so a JSON string containing
  them is written as it is (`plainCheck_sound`).
* `hashSel`: SHA-256 chaining over `K` blocks with the output of the block a public mask names
  (`hashSel_sound`), so one circuit serves every message length up to `64 K` bytes.
-/

namespace PanZk.Passkey.VcGadgets

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Passkey.Sha256Slab (u wd u_bit u8_toNat andRow_eq)
open PanZk.Passkey.Sha256Words
open PanZk.Passkey.Sha256ArxChain (ShaSat chainInsts chain_sound)

set_option autoImplicit false

/-! ## The builder -/

/-- One constraint of a circuit. -/
inductive Con where
  | row (r : SlabAndRow)
  | mul (r : SlabMul64Row)
  | read (rd : ShoutReadRow)
  /-- One SHA-256 compression: 24 input words, 8 output words. -/
  | sha (x : List Nat × List Nat)
  /-- One 12-round Keccak permutation in the 325 words from `b`. -/
  | perm (b : Nat)

abbrev Tables := List ShoutTableDecl

def Con.Sat (T : Tables) (w : Nat → BitVec 64) : Con → Prop
  | .row r => r.Sat w
  | .mul r => r.Sat w
  | .read rd => rd.Sat T w
  | .sha x => ShaSat w x
  | .perm b => ∀ r ∈ Dsig.Compiler.SlabKeccak.emitTurboShake12OneBlock b, r.Sat w

/-- A builder: from the next free word, a value, the next free word after it, and constraints. -/
def G (α : Type) : Type := Nat → α × Nat × List Con

instance : Monad G where
  pure a := fun n => (a, n, [])
  bind m k := fun n =>
    let r := m n
    let s := k r.1 r.2.1
    (s.1, s.2.1, r.2.2 ++ s.2.2)

/-- `P` holds of what `m` returns whenever `m`'s constraints hold. -/
def Sound (T : Tables) (w : Nat → BitVec 64) {α : Type} (m : G α) (P : α → Prop) : Prop :=
  ∀ n, (∀ c ∈ (m n).2.2, c.Sat T w) → P (m n).1

section
variable {T : Tables} {w : Nat → BitVec 64}

theorem Sound.pure {α : Type} {a : α} {P : α → Prop} (h : P a) : Sound T w (Pure.pure a : G α) P :=
  fun _ _ => h

theorem Sound.bind {α β : Type} {m : G α} {k : α → G β} {P : α → Prop} {Q : β → Prop}
    (hm : Sound T w m P) (hk : ∀ a, P a → Sound T w (k a) Q) : Sound T w (m >>= k) Q := by
  intro n h
  exact hk _ (hm n fun c hc => h c (List.mem_append_left _ hc)) _
    fun c hc => h c (List.mem_append_right _ hc)

theorem Sound.weaken {α : Type} {m : G α} {P Q : α → Prop} (hm : Sound T w m P)
    (h : ∀ a, P a → Q a) : Sound T w m Q := fun n hc => h _ (hm n hc)

/-- `m` fresh words, word `j` with the constraints `f base j`. -/
def words (m : Nat) (f : Nat → Nat → List Con) : G Nat :=
  fun n => (n, n + m, (List.range m).flatMap (f n))

theorem words_sound (m : Nat) (f : Nat → Nat → List Con) :
    Sound T w (words m f) fun b => ∀ j, j < m → ∀ c ∈ f b j, c.Sat T w := by
  intro n h j hj c hc
  exact h c (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, hc⟩)

def emit (cs : List Con) : G Unit := fun n => ((), n, cs)

theorem emit_sound (cs : List Con) : Sound T w (emit cs) fun _ => ∀ c ∈ cs, c.Sat T w :=
  fun _ h => h

/-- A `SlabM` gadget as a builder. -/
def liftM {α : Type} (m : SlabM α) : G α := fun n =>
  let r := m.run { nextWord := n }
  (r.1, r.2.nextWord, r.2.rowsRev.reverse.map Con.row ++ r.2.mulRowsRev.reverse.map Con.mul)

theorem liftM_sound {α : Type} {m : SlabM α} {P : α → Prop} (h : SlabSound w m P) :
    Sound T w (liftM m) P := by
  intro n hc
  refine h.hold _ ⟨fun r hr => ?_, fun r hr => ?_⟩
  · exact hc (.row r) (List.mem_append_left _ (List.mem_map.2 ⟨r, List.mem_reverse.2 hr, rfl⟩))
  · exact hc (.mul r) (List.mem_append_right _ (List.mem_map.2 ⟨r, List.mem_reverse.2 hr, rfl⟩))

/-- `body 0, body 1, .., body (d - 1)` in turn. -/
def loop {α : Type} (body : Nat → α → G α) : Nat → α → G α
  | 0, a => Pure.pure a
  | d + 1, a => loop body d a >>= body d

theorem loop_sound {α : Type} (body : Nat → α → G α) (Inv : Nat → α → Prop) (a : α) (h0 : Inv 0 a) :
    ∀ d, (∀ t b, t < d → Inv t b → Sound T w (body t b) (Inv (t + 1))) →
      Sound T w (loop body d a) (Inv d)
  | 0, _ => Sound.pure h0
  | d + 1, h => (loop_sound body Inv a h0 d fun t b ht => h t b (by omega)).bind
      fun b hb => h d b (Nat.lt_succ_self d) hb

end

/-! ## Byte streams -/

/-- A byte stream: word `j` holds bytes `4 j .. 4 j + 3` big-endian in its low half; `none` is a
zero word. -/
abbrev Src := Nat → Option Nat

/-- The words from `b`, `m` of them. -/
def at' (b m : Nat) : Src := fun j => if j < m then some (b + j) else none

def Src.lin (X : Src) (j : Nat) (op : SlabShiftOp) : SlabLin :=
  match X j with
  | some i => SlabLin.shift i op
  | none => SlabLin.zero

def Src.val (w : Nat → BitVec 64) (X : Src) (j : Nat) : BitVec 64 :=
  match X j with
  | some i => w i
  | none => 0#64

/-- Byte `p` of a stream. -/
def B (w : Nat → BitVec 64) (X : Src) (p : Nat) : UInt8 := beByte (u (X.val w (p / 4))) (p % 4)

/-- Bit `i` of byte `p` of the word `x`, `p < 4`. -/
def wbit (x : BitVec 64) (p i : Nat) : Bool := x.getLsbD (8 * (3 - p) + i)

theorem beByte_u_bit (x : BitVec 64) (k i : Nat) (hk : k < 4) (hi : i < 8) :
    (beByte (u x) k).toBitVec.getLsbD i = wbit x k i := by
  rw [beByte_bit _ k i hk hi, u_bit _ _ (by omega)]; rfl

theorem beByte_u_eq {x : BitVec 64} {k : Nat} {b : UInt8} (hk : k < 4)
    (h : ∀ i, i < 8 → wbit x k i = b.toBitVec.getLsbD i) : beByte (u x) k = b :=
  u8_ext fun i hi => by rw [beByte_u_bit x k i hk hi, h i hi]

theorem beByte_u_congr {x y : BitVec 64} {k l : Nat} (hk : k < 4) (hl : l < 4)
    (h : ∀ i, i < 8 → wbit x k i = wbit y l i) : beByte (u x) k = beByte (u y) l :=
  beByte_u_eq hk fun i hi => by rw [h i hi, beByte_u_bit y l i hl hi]

theorem beByte_zero (k : Nat) (hk : k < 4) : beByte (u 0#64) k = 0 :=
  beByte_u_eq hk fun i _ => by simp [wbit]

theorem eval_src (X : Src) (j : Nat) (op : SlabShiftOp) (w : Nat → BitVec 64) (i : Nat) (hi : i < 64) :
    ((X.lin j op).eval w).getLsbD i = (op.src i).elim false (X.val w j).getLsbD := by
  unfold Src.lin Src.val
  cases X j with
  | some x => simp only [eval_shift]; exact SlabShiftOp.getLsbD_eval _ _ _ hi
  | none => simp only [eval_zero]; cases op.src i <;> simp

theorem eval_src_id (X : Src) (j : Nat) (w : Nat → BitVec 64) : (X.lin j .id).eval w = X.val w j := by
  unfold Src.lin Src.val
  cases X j with
  | some x => simp only [eval_shift]; rfl
  | none => rfl

theorem at'_val (w : Nat → BitVec 64) (b m j : Nat) (hj : j < m) : (at' b m).val w j = w (b + j) := by
  simp [Src.val, at', hj]

theorem B_at' (w : Nat → BitVec 64) (b m p : Nat) (hp : p < 4 * m) :
    B w (at' b m) p = beByte (u (w (b + p / 4))) (p % 4) := by
  rw [B, at'_val w b m _ (by omega)]

/-! ## Masks -/

def fullMask : MaskCode := ⟨6, 0, 63⟩

/-- Bit `k` of word `o`, on every bit. -/
def bitMask (o k : Nat) : SlabLin := SlabLin.shift o (.rsm ⟨(k + 1) % 64, by omega⟩ 63 fullMask)

theorem allOnes_bit (i : Nat) (hi : i < 64) : (BitVec.allOnes 64).getLsbD i = true := by
  rw [BitVec.getLsbD_allOnes]; exact decide_eq_true hi

theorem bitMask_bit (o k : Nat) (hk : k < 64) (w : Nat → BitVec 64) (i : Nat) (hi : i < 64) :
    ((bitMask o k).eval w).getLsbD i = (w o).getLsbD k := by
  rw [bitMask, eval_shift, SlabShiftOp.getLsbD_eval _ _ _ hi]
  have hm : fullMask.bit i = true := by
    simp only [fullMask, MaskCode.bit, MaskCode.period]
    exact decide_eq_true (by show (i + 64 - 0) % 64 ≤ 63; omega)
  simp only [SlabShiftOp.src, hm, ↓reduceIte, Option.elim]
  congr 1
  show (min (i + 63) 63 + (k + 1) % 64) % 64 = k
  omega

/-- The row `y = if m then a else x`, bit by bit. -/
def muxRow (m a x y : SlabLin) : SlabAndRow := ⟨m, a.xor x, y.xor x⟩

theorem muxRow_bit {m a x y : SlabLin} {w : Nat → BitVec 64} (h : (muxRow m a x y).Sat w) (i : Nat)
    (hi : i < 64) : (y.eval w).getLsbD i =
      if (m.eval w).getLsbD i then (a.eval w).getLsbD i else (x.eval w).getLsbD i := by
  have e := congrArg (fun z => BitVec.getLsbD z i) (andRow_eq h)
  simp only [eval_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor] at e
  revert e
  cases (m.eval w).getLsbD i <;> cases (a.eval w).getLsbD i <;> cases (x.eval w).getLsbD i <;>
    cases (y.eval w).getLsbD i <;> simp

/-! ## The window at an offset -/

/-- Word `j` of the stream moved `s` bytes: its byte `p` is byte `p + s` of `X`. -/
def shl (X : Src) (s j : Nat) : SlabLin :=
  if s % 4 = 0 then X.lin (j + s / 4) .id
  else (X.lin (j + s / 4) (.sll32 (UInt8.ofNat (8 * (s % 4))))).xor
    (X.lin (j + s / 4 + 1) (.srl32 (UInt8.ofNat (32 - 8 * (s % 4)))))

theorem shl_byte (X : Src) (s : Nat) (w : Nat → BitVec 64) (p : Nat) :
    beByte (u ((shl X s (p / 4)).eval w)) (p % 4) = B w X (p + s) := by
  have hk : p % 4 < 4 := Nat.mod_lt _ (by decide)
  have hl : (p + s) % 4 < 4 := Nat.mod_lt _ (by decide)
  unfold shl B
  by_cases h0 : s % 4 = 0
  · rw [ite_eq_left h0, eval_src_id, show (p + s) / 4 = p / 4 + s / 4 by omega, show (p + s) % 4 = p % 4 by omega]
  · rw [ite_eq_right h0]
    apply beByte_u_congr hk hl
    intro i hi
    unfold wbit
    rw [eval_xor, BitVec.getLsbD_xor, eval_src _ _ _ _ _ (by omega), eval_src _ _ _ _ _ (by omega)]
    have e1 : (UInt8.ofNat (8 * (s % 4))).toNat = 8 * (s % 4) := u8_toNat _ (by omega)
    have e2 : (UInt8.ofNat (32 - 8 * (s % 4))).toNat = 32 - 8 * (s % 4) := u8_toNat _ (by omega)
    simp only [SlabShiftOp.src, e1, e2]
    by_cases hc : p % 4 + s % 4 < 4
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      simp only [Option.elim, Bool.xor_false]
      rw [show (p + s) / 4 = p / 4 + s / 4 by omega]
      congr 1; omega
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [Option.elim, Bool.false_xor]
      rw [show (p + s) / 4 = p / 4 + s / 4 + 1 by omega]
      congr 1; omega

/-- One round: `m` words of `X`, moved `2^k` bytes when bit `k` of word `o` is set. -/
def stage (X : Src) (o k m : Nat) : G Src := do
  let b ← words m fun b j => [.row (muxRow (bitMask o k) (shl X (2 ^ k) j) (X.lin j .id) (SlabLin.word (b + j)))]
  pure (at' b m)

theorem stage_sound {T : Tables} {w : Nat → BitVec 64} (X : Src) (o k m : Nat) (hk : k < 64) :
    Sound T w (stage X o k m) fun Y =>
      ∀ p, p < 4 * m → B w Y p = B w X (p + if (w o).getLsbD k then 2 ^ k else 0) := by
  refine (words_sound _ _).bind fun b hb => Sound.pure fun p hp => ?_
  have hr : (muxRow (bitMask o k) (shl X (2 ^ k) (p / 4)) (X.lin (p / 4) .id) (SlabLin.word (b + p / 4))).Sat w :=
    hb (p / 4) (by omega) _ (List.mem_singleton_self _)
  have hk4 : p % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [B_at' w b m p hp]
  have bits : ∀ i, i < 8 → wbit (w (b + p / 4)) (p % 4) i =
      if (w o).getLsbD k then wbit ((shl X (2 ^ k) (p / 4)).eval w) (p % 4) i
        else wbit (X.val w (p / 4)) (p % 4) i := by
    intro i hi
    have := muxRow_bit hr (8 * (3 - p % 4) + i) (by omega)
    rw [bitMask_bit o k hk w _ (by omega), eval_word, eval_src_id] at this
    exact this
  cases hbit : (w o).getLsbD k with
  | true =>
    simp only [hbit, ↓reduceIte] at bits ⊢
    rw [← shl_byte X (2 ^ k) w p]
    exact beByte_u_congr hk4 hk4 bits
  | false =>
    simp only [hbit, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at bits ⊢
    exact beByte_u_congr hk4 hk4 bits

/-- The `4 W` bytes of `X` from offset `w o mod 2^K`. -/
def window (o W : Nat) : Nat → Src → G Src
  | 0, X => pure X
  | K + 1, X => do
    let Y ← stage X o K (W + (2 ^ K + 2) / 4)
    window o W K Y

theorem window_sound {T : Tables} {w : Nat → BitVec 64} (o W : Nat) :
    ∀ (K : Nat) (X : Src), K ≤ 64 → Sound T w (window o W K X) fun Y =>
      ∀ p, p < 4 * W → B w Y p = B w X (p + (w o).toNat % 2 ^ K)
  | 0, X, _ => Sound.pure fun p _ => by simp [Nat.mod_one]
  | K + 1, X, hK => by
    refine (stage_sound X o K _ (by omega)).bind fun Y hY => ?_
    refine (window_sound o W K Y (by omega)).weaken fun Z hZ p hp => ?_
    have hlt : (w o).toNat % 2 ^ K < 2 ^ K := Nat.mod_lt _ (Nat.two_pow_pos K)
    have hs : (w o).toNat % 2 ^ (K + 1) = (w o).toNat % 2 ^ K + if (w o).getLsbD K then 2 ^ K else 0 := by
      rw [Nat.pow_succ, Nat.mod_mul, show (w o).getLsbD K = (w o).toNat.testBit K from rfl,
        Nat.testBit_eq_decide_div_mod_eq]
      have : (w o).toNat / 2 ^ K % 2 = 0 ∨ (w o).toNat / 2 ^ K % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [hZ p hp, hY _ (by omega), hs, Nat.add_assoc]

/-! ## Public byte masks -/

/-- A stream of masks: byte `p` is `255` where `act p` and `0` elsewhere. -/
def IsMask (w : Nat → BitVec 64) (A : Src) (act : Nat → Bool) (n : Nat) : Prop :=
  ∀ p, p < 4 * n → B w A p = if act p then 255 else 0

theorem mask_bit {w : Nat → BitVec 64} {A : Src} {act : Nat → Bool} {n : Nat} (h : IsMask w A act n)
    (p : Nat) (hp : p < 4 * n) (i : Nat) (hi : i < 8) : wbit (A.val w (p / 4)) (p % 4) i = act p := by
  have e := h p hp
  have := beByte_u_bit (A.val w (p / 4)) (p % 4) i (Nat.mod_lt _ (by decide)) hi
  rw [← this]
  show ((B w A p).toBitVec).getLsbD i = _
  rw [e]
  have ff : (255 : UInt8).toBitVec.getLsbD i = true := by
    obtain h | h | h | h | h | h | h | h :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals (subst h; rfl)
  cases act p
  · simp
  · simpa using ff

/-- The byte `s` in all four places of a word. -/
def rep (s : UInt8) : BitVec 64 := BitVec.ofNat 64 (s.toNat * 0x01010101)

set_option maxRecDepth 100000 in
theorem rep_nat : ∀ s : Fin 256, s.val * 0x01010101 / 16777216 % 256 = s.val ∧ s.val * 0x01010101 / 65536 % 256 = s.val ∧
    s.val * 0x01010101 / 256 % 256 = s.val ∧ s.val * 0x01010101 % 256 = s.val := by
  decide

theorem rep_byte (s : UInt8) (k : Nat) (hk : k < 4) : beByte (u (rep s)) k = s := by
  have hs := s.toNat_lt
  have hu : (u (rep s)).toNat = s.toNat * 0x01010101 := by
    unfold u rep
    show ((BitVec.ofNat 64 (s.toNat * 0x01010101)).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have e : ∀ q, q < 4 → beByte (u (rep s)) q = UInt8.ofNat s.toNat := by
    intro q hq
    obtain h | h | h | h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    · subst h; simp only [beByte, hu]; rw [(rep_nat ⟨_, hs⟩).1]
    · subst h; simp only [beByte, hu]; rw [(rep_nat ⟨_, hs⟩).2.1]
    · subst h; simp only [beByte, hu]; rw [(rep_nat ⟨_, hs⟩).2.2.1]
    · subst h; simp only [beByte, hu]; rw [(rep_nat ⟨_, hs⟩).2.2.2]
  rw [e k hk, UInt8.ofNat_toNat]

/-- The words of a stream as linear forms. -/
def Src.id (X : Src) (j : Nat) : SlabLin := X.lin j .id

/-- `IsMask` for masks given as linear forms, so that a constant can be one. -/
def IsMaskLin (w : Nat → BitVec 64) (A : Nat → SlabLin) (act : Nat → Bool) (n : Nat) : Prop :=
  ∀ p, p < 4 * n → ∀ i, i < 8 → wbit ((A (p / 4)).eval w) (p % 4) i = act p

theorem IsMask.lin {w : Nat → BitVec 64} {A : Src} {act : Nat → Bool} {n : Nat} (h : IsMask w A act n) :
    IsMaskLin w A.id act n := fun p hp i hi => by
  rw [Src.id, eval_src_id]; exact mask_bit h p hp i hi

/-- Bytes outside the mask `A` replaced by `s`. -/
def gate (X : Src) (A : Nat → SlabLin) (s : UInt8) (m : Nat) : G Src := do
  let b ← words m fun b j =>
    [.row (muxRow (A j) (X.lin j .id) (SlabLin.const (rep s)) (SlabLin.word (b + j)))]
  pure (at' b m)

theorem gate_sound {T : Tables} {w : Nat → BitVec 64} (X : Src) (A : Nat → SlabLin) (s : UInt8) (m : Nat)
    (act : Nat → Bool) (hA : IsMaskLin w A act m) :
    Sound T w (gate X A s m) fun Y => ∀ p, p < 4 * m → B w Y p = if act p then B w X p else s := by
  refine (words_sound _ _).bind fun b hb => Sound.pure fun p hp => ?_
  have hr := hb (p / 4) (by omega) _ (List.mem_singleton_self _)
  have hk4 : p % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [B_at' w b m p hp]
  have bits : ∀ i, i < 8 → wbit (w (b + p / 4)) (p % 4) i =
      if act p then wbit (X.val w (p / 4)) (p % 4) i else wbit (rep s) (p % 4) i := by
    intro i hi
    have := muxRow_bit hr (8 * (3 - p % 4) + i) (by omega)
    rw [eval_word, eval_src_id, eval_const] at this
    have hm := hA p hp i hi
    unfold wbit at hm ⊢
    rw [this, hm]
  cases hact : act p with
  | true =>
    simp only [hact, ↓reduceIte] at bits ⊢
    exact beByte_u_congr hk4 hk4 bits
  | false =>
    simp only [hact, Bool.false_eq_true, ↓reduceIte] at bits ⊢
    rw [← rep_byte s _ hk4]
    exact beByte_u_congr hk4 hk4 bits

/-! ## The template -/

/-- Word `j` of the stream agrees with the public word `t j`, which holds the literal bytes in its
low half and their mask in its high half. -/
def litRows (X : Src) (t : Nat → Nat) (m : Nat) : List Con :=
  (List.range m).map fun j =>
    .row ⟨(X.lin j .id).xor (SlabLin.word (t j)), SlabLin.shift (t j) (.srl 32), SlabLin.zero⟩

/-- What a public template word holds: byte `p` is `v` when `lit p = some v`, and free when it is
`none`. -/
def IsLit (w : Nat → BitVec 64) (t : Nat → Nat) (lit : Nat → Option UInt8) (n : Nat) : Prop :=
  ∀ p, p < 4 * n → ∀ v, lit p = some v → beByte (u (w (t (p / 4)))) (p % 4) = v ∧
    ∀ i, i < 8 → (w (t (p / 4))).getLsbD (32 + (8 * (3 - p % 4) + i)) = true

theorem litRows_sound {T : Tables} {w : Nat → BitVec 64} (X : Src) (t : Nat → Nat) (m : Nat)
    (lit : Nat → Option UInt8) (ht : IsLit w t lit m) (h : ∀ c ∈ litRows X t m, c.Sat T w) :
    ∀ p, p < 4 * m → ∀ v, lit p = some v → B w X p = v := by
  intro p hp v hv
  obtain ⟨h1, h2⟩ := ht p hp v hv
  have hk4 : p % 4 < 4 := Nat.mod_lt _ (by decide)
  have hr : (SlabAndRow.mk ((X.lin (p / 4) .id).xor (SlabLin.word (t (p / 4))))
      (SlabLin.shift (t (p / 4)) (.srl 32)) SlabLin.zero).Sat w :=
    h (.row _) (List.mem_map.2 ⟨p / 4, List.mem_range.2 (by omega), rfl⟩)
  rw [← h1]
  refine beByte_u_congr hk4 hk4 fun i hi => ?_
  have e := congrArg (fun z => BitVec.getLsbD z (8 * (3 - p % 4) + i)) (andRow_eq hr)
  have h32 : (32 : UInt8).toNat = 32 := rfl
  rw [eval_zero, eval_xor, eval_src_id, eval_word, eval_shift, eval_srl _ _ (by decide), h32] at e
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero,
    h2 i hi, Bool.and_true] at e
  unfold wbit
  revert e
  cases (X.val w (p / 4)).getLsbD (8 * (3 - p % 4) + i) <;>
    cases (w (t (p / 4))).getLsbD (8 * (3 - p % 4) + i) <;> simp

end PanZk.Passkey.VcGadgets
