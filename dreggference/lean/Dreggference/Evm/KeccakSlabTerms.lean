-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabShift

/-!
# One term of a key, read and added to its block's sums

A key's `WPRG` holds, for each side of each row, a range of terms of six bytes: a word index, a shift's tag and its amount.
`Ent` is a term read off the call data (`entAt`), `Ent.Ok` what the contract checks of it, and `Ent.slot` the bucket of its
canonical shift, none when the shift maps every word to zero.

`decode_wp`: the raw code `decodeCode` leaves a term's fields as `live` and `Ent.Ok` say. `Sums` is the work area of `fWeights`
inside a block of rows: which slots have sums (`ids`), which sums the block has touched (`ls`), and what they hold, the sum
of the joint table's entries over the block's terms of that slot and word block. `term_wp`: one turn of the term loop checks
the term and adds it to `Sums`.
-/

namespace Dreggference.Evm.KeccakSlab.Run
open Jaune Dreggference.Evm Dreggference.Evm.KeccakSlab
open Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.P3WideTimes (word word_length)
open Dreggference.Evm.KeccakSlab.Mul (rep rep_lt rep_add rep_one rep_zero)
open Dreggference.Evm.KeccakSlab.Binding (wordAt' wordAt_lt)
open Dreggference.Evm.P3GateField (F)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit (SlabShiftOp)
open Dsig.Verifier.WiringSpec (sumList)
open Dsig.Verifier.WordRowsSpec (sumList_append)
set_option autoImplicit false

/-! ## Terms -/

structure Ent where
  row : Nat
  side : Nat
  word : Nat
  tag : Nat
  arg : Nat

/-- The term at a byte of the call data: two bytes of word index, two that must be zero, the tag, the amount. -/
def entAt (data : Bytes) (row side p : Nat) : Ent :=
  let s := wordAt' data p
  ⟨row, side, (s >>> 248) ||| ((s >>> 232) &&& 0xff00), (s >>> 208 &&& 0xffff) >>> 8, (s >>> 208 &&& 0xffff) &&& 0xff⟩

/-- The canonical amount of a shift, none when it maps every word to zero. -/
def live (t a : Nat) : Option Nat :=
  if t = 1 ∨ t = 2 then if a < 64 then some a else none
  else if t = 3 then some (min a 63)
  else if t = 4 then some (a % 32)
  else if t = 5 then some (a % 64)
  else if t = 6 ∨ t = 7 then if a < 32 then some a else none
  else some 0

def Ent.slot (e : Ent) : Option Nat := (live e.tag e.arg).map fun a => 512 * e.side + 64 * e.tag + a

/-- What the contract checks: the word is one of the circuit's, the tag is known, the identity has no amount. -/
structure Ent.Ok (W : Nat) (e : Ent) : Prop where
  word : e.word < W
  tag : e.tag ≤ 7
  id : e.tag = 0 → e.arg = 0

theorem live_canon {t a b : Nat} (ht : t ≤ 7) (h : live t a = some b) : Canon t b := by
  unfold live at h
  refine ⟨ht, ?_, ?_⟩ <;> (repeat' split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> omega

theorem slot_lt {e : Ent} {W s : Nat} (ok : e.Ok W) (hs : e.side < 3) (h : e.slot = some s) : s < 1536 := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
  have := (live_canon ok.tag ha).2.1
  have := ok.tag
  omega

theorem slot_xor : ∀ s : Fin 3, ∀ t : Fin 8, ∀ a : Fin 64, (s.val * 512) ^^^ ((t.val <<< 6) ^^^ a.val) = 512 * s.val + 64 * t.val + a.val := by decide +kernel

/-! ## Bits -/

theorem and32 (x : Nat) : x &&& 0xffffffff = x % 2 ^ 32 := Nat.and_two_pow_sub_one_eq_mod x 32
theorem and16 (x : Nat) : x &&& 0xffff = x % 2 ^ 16 := Nat.and_two_pow_sub_one_eq_mod x 16
theorem and8 (x : Nat) : x &&& 0xff = x % 2 ^ 8 := Nat.and_two_pow_sub_one_eq_mod x 8
theorem and192 (x : Nat) : x &&& m192 = x % 2 ^ 192 := Nat.and_two_pow_sub_one_eq_mod x 192

/-- Disjoint bits: `xor` is a sum. -/
theorem xor_high {x k : Nat} (h : x < 2 ^ k) (y : Nat) : x ^^^ (2 ^ k * y) = 2 ^ k * y + x := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ h, Nat.testBit_two_pow_mul]
  by_cases q : j < k
  · simp [q, Nat.not_le.2 q]
  · have : x.testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [q, this, Nat.not_lt.1 q]

/-- A list entry: the sum's address, the slot from bit 32, the word block from bit 48. -/
theorem pack {x s w : Nat} (hx : x < 2 ^ 32) (hs : s < 2 ^ 16) : x ^^^ ((s * 2 ^ 32) ^^^ (w * 2 ^ 48)) = x + 2 ^ 32 * s + 2 ^ 48 * w := by
  rw [← Nat.xor_assoc, Nat.mul_comm s, Nat.mul_comm w, xor_high hx, xor_high (by omega)]; omega

theorem unpack_slot {x s w : Nat} (hx : x < 2 ^ 32) (hs : s < 2 ^ 16) : (x + 2 ^ 32 * s + 2 ^ 48 * w) / 2 ^ 32 % 2 ^ 16 = s := by
  rw [show x + 2 ^ 32 * s + 2 ^ 48 * w = x + 2 ^ 32 * (s + 2 ^ 16 * w) by omega, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hx, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
theorem unpack_block {x s w : Nat} (hx : x < 2 ^ 32) (hs : s < 2 ^ 16) : (x + 2 ^ 32 * s + 2 ^ 48 * w) / 2 ^ 48 = w := by
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- A stamped sum plus an element. -/
theorem stamped {S v g : Nat} (hv : v < 2 ^ 192) (hg : g < 2 ^ 192) : (S * 2 ^ 192 + v) ^^^ g = S * 2 ^ 192 + (v ^^^ g) := by
  rw [Nat.mul_comm S, ← xor_high hv, ← xor_high (Nat.xor_lt_two_pow hv hg)]; ac_rfl

/-! ## Steps -/

theorem wipe_out {m : Mem} {i n j : Nat} (h : j < i ∨ i + n ≤ j) : wipe m i n j = m j := ite_eq_right (by omega)
theorem wipe_in {m : Mem} {i n j : Nat} (h : i ≤ j ∧ j < i + n) : wipe m i n j = 0 := ite_eq_left h

/-- Read a memory after writes. -/
macro "mem" : tactic => `(tactic| simp (disch := omega) only [put_same, put_ne, wipe_out, wipe_in])

/-- The conditions of an expression over numbered words. -/
macro "oks" : tactic => `(tactic| (simp [X.ok, X.adr, X.idx, X.inc, X.le, X.ne, X.xors, listX, R, Fr]; done))

section
variable {data : Bytes} {Γ : Nat → Option Spec} {rank : Nat}

theorem wp_cons (a b : S) (l : List S) (Q : Mem → Prop) (μ : Mem) :
    (S.block (a :: b :: l)).wp data Γ rank Q μ = a.wp data Γ rank (fun ν => (S.block (b :: l)).wp data Γ rank Q ν) μ := rfl
theorem wp_one (a : S) (Q : Mem → Prop) (μ : Mem) : (S.block [a]).wp data Γ rank Q μ = a.wp data Γ rank Q μ := rfl

theorem wp_set {i x : Nat} {v : X} {Q : Mem → Prop} {μ : Mem} (hi : i < 2 ^ 64) (o : v.ok data μ) (e : v.ev data μ = x) (h : Q (put μ i x)) : (S.set i v).wp data Γ rank Q μ := by
  subst e; exact ⟨hi, o, h⟩
theorem wp_store {p x : Nat} {a v : X} {Q : Mem → Prop} {μ : Mem} (oa : a.ok data μ) (ov : v.ok data μ) (ea : a.ev data μ = 32 * p) (e : v.ev data μ = x)
    (h : Q (put μ p x)) : (S.store a v).wp data Γ rank Q μ := by
  subst e; exact ⟨oa, ov, by rw [ea]; omega, by rw [ea, Nat.mul_div_cancel_left _ (by decide)]; exact h⟩
theorem wp_store' {p x : Nat} {a v : X} {Q : Mem → Prop} {μ : Mem} (oa : a.ok data μ) (ea : a.ev data μ = 32 * p) (e : v.ok data μ ∧ v.ev data μ = x)
    (h : Q (put μ p x)) : (S.store a v).wp data Γ rank Q μ := wp_store oa e.1 ea e.2 h
theorem wp_when {c : X} {b : S} {Q : Mem → Prop} {μ : Mem} (p : Prop) [Decidable p] (o : c.ok data μ) (e : c.ev data μ = if p then 1 else 0)
    (t : p → b.wp data Γ rank Q μ) (f : ¬ p → Q μ) : (S.when' c b).wp data Γ rank Q μ :=
  ⟨o, fun h => t (ite01.1 (e ▸ h)), fun h => f (ite00.1 (e ▸ h))⟩
theorem wp_need {c : X} {Q : Mem → Prop} {μ : Mem} (p : Prop) [Decidable p] (hr : fnReject < rank) (o : c.ok data μ) (e : c.ev data μ = if p then 1 else 0)
    (h : p → Q μ) : (S.need c errVk).wp data Γ rank Q μ := ⟨hr, by decide, o, fun g => h (ite01.1 (e ▸ g))⟩
theorem wp_zero {i n p : Nat} {Q : Mem → Prop} {μ : Mem} (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (e : μ i = 32 * p) (h : Q (wipe μ p n)) : (S.zero i n).wp data Γ rank Q μ :=
  ⟨hi, hn, by rw [e]; omega, by rw [e, Nat.mul_div_cancel_left _ (by decide)]; exact h⟩

theorem m_ok {a : X} {μ : Mem} {p : Nat} (o : a.ok data μ) (e : a.ev data μ = 32 * p) : (X.m a).ok data μ := ⟨o, by rw [e]; omega⟩
theorem m_ev {a : X} {μ : Mem} {p : Nat} (e : a.ev data μ = 32 * p) : (X.m a).ev data μ = μ p := by
  show μ (a.ev data μ / 32) = _; rw [e, Nat.mul_div_cancel_left _ (by decide)]
theorem ne_ev {a b : X} {μ : Mem} {x y : Nat} (ha : a.ev data μ = x) (hb : b.ev data μ = y) : (X.ne a b).ev data μ = if ¬ x = y then 1 else 0 := by
  subst ha hb
  show (if (if a.ev data μ = b.ev data μ then 1 else 0) = 0 then 1 else 0) = _
  by_cases h : a.ev data μ = b.ev data μ <;> simp [h]

/-! ## The decoder -/

/-- The memory that `decodeCode` leaves. -/
def decF (F : Nat → UInt8) : Nat → UInt8 :=
  let s := val F (32 * 671)
  let F1 := ViewCall.upd F (32 * 740) (word (((decW s >>> val F (32 * 726)) <<< 5) % 2 ^ 256))
  let F2 := ViewCall.upd F1 (32 * 741) (word (((val F1 (32 * 742) &&& decW s) <<< 5) % 2 ^ 256))
  let F3 := ViewCall.upd F2 (32 * 739) (word (decOk (val F2 (32 * 656)) s))
  let F4 := ViewCall.upd F3 (32 * 738) (word (decLive (decV s)))
  ViewCall.upd F4 (32 * 670) (word (decArg (val F4 (32 * 676)) (decV s)))

set_option maxRecDepth 100000 in
theorem decode_run (cd : Bytes) (F : Nat → UInt8) : prun cd (EvmDsl.seqList decodeCode) (F, []) = some (decF F, []) := by rfl

theorem decOk_lt (W s : Nat) : decOk W s < 2 ^ 256 := by
  refine Nat.lt_of_le_of_lt Nat.and_le_left ?_; split <;> decide
theorem decLive_lt (v : Nat) : decLive v < 2 ^ 256 := by unfold decLive; split <;> decide
theorem decArg_lt {src : Nat} (h : src < 2 ^ 256) (v : Nat) : decArg src v < 2 ^ 256 :=
  Nat.xor_lt_two_pow h (Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide))
    (Nat.lt_of_le_of_lt Nat.and_le_left (by decide))))

theorem decode_view (F : Nat → UInt8) : view (decF F) = decodeMem (view F) := by
  have rd : ∀ (G : Nat → UInt8) (i : Nat), val G (32 * i) = view G i := fun _ _ => rfl
  have m : ∀ x, x % 2 ^ 256 < 2 ^ 256 := fun x => Nat.mod_lt _ (by decide)
  unfold decF decodeMem
  simp only [rd]
  rw [view_put _ 670 (decArg_lt (view_lt _ _) _), view_put _ 738 (decLive_lt _), view_put _ 739 (decOk_lt _ _), view_put _ 741 (m _), view_put _ 740 (m _)]
  mem

/-- The decoder on the four bytes that it accepts: `live`. -/
theorem dec_table : ∀ t : Fin 8, ∀ a : Fin 256, (t.val = 0 → a.val = 0) →
    (match live ((256 * t.val + a.val) >>> 8) ((256 * t.val + a.val) &&& 0xff) with
      | some c => decLive (256 * t.val + a.val) == 1 && decAmt (256 * t.val + a.val) == c | none => decLive (256 * t.val + a.val) == 0) = true := by decide +kernel

theorem decode_ok {data : Bytes} {i σ p W : Nat} (h : decOk W (wordAt' data p) ≠ 0) (hσ : σ < 3) :
    (entAt data i σ p).Ok W ∧ (∀ s, (entAt data i σ p).slot = some s → decLive (decV (wordAt' data p)) = 1 ∧ decArg (σ * 512) (decV (wordAt' data p)) = s) ∧
      ((entAt data i σ p).slot = none → decLive (decV (wordAt' data p)) = 0) := by
  generalize hs : wordAt' data p = s at h
  let e := entAt data i σ p
  have hw : decW s = e.word := by show _ = (_ ||| _); rw [hs, Nat.and_comm]; rfl
  have u : e.tag = (s >>> 208 &&& 0xffff) >>> 8 ∧ e.arg = (s >>> 208 &&& 0xffff) &&& 0xff := by rw [← hs]; exact ⟨rfl, rfl⟩
  have hv : decV s = s >>> 208 % 2 ^ 32 := by unfold decV; rw [Nat.and_comm]; exact and32 _
  have h1 : decW s < W := by
    by_cases q : decW s < W
    · exact q
    · exact absurd (by unfold decOk; rw [ite_eq_right q, Nat.zero_and]) h
  have h2 : decV s = 0 ∨ (256 ≤ decV s ∧ decV s < 2048) := by
    by_cases q : decV s = 0
    · exact .inl q
    · right
      by_cases r : (2 ^ 256 + decV s - 0x100) % 2 ^ 256 < 0x700
      · have : decV s < 2 ^ 32 := by rw [hv]; omega
        omega
      · exact absurd (by unfold decOk; rw [ite_eq_right q, ite_eq_right r]; simp) h
  have lt : decV s < 2048 := by omega
  have uv : s >>> 208 &&& 0xffff = decV s := by rw [and16]; omega
  rw [uv] at u
  have tb := dec_table ⟨decV s / 256, by omega⟩ ⟨decV s % 256, by omega⟩ (by show decV s / 256 = 0 → decV s % 256 = 0; omega)
  simp only [Nat.div_add_mod, ← u.1, ← u.2] at tb
  have t7 : e.tag ≤ 7 := by rw [u.1, Nat.shiftRight_eq_div_pow]; omega
  refine ⟨⟨hw ▸ h1, t7, fun z => ?_⟩, fun x hx => ?_, fun hx => ?_⟩
  · show e.arg = 0
    have z : e.tag = 0 := z
    rw [u.1, Nat.shiftRight_eq_div_pow] at z; rw [u.2, and8]; omega
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hx
    have hc : live e.tag e.arg = some c := hc
    rw [hc] at tb
    simp only [Bool.and_eq_true, beq_iff_eq] at tb
    refine ⟨tb.1, ?_⟩
    have cn := (live_canon t7 hc).2.1
    unfold decArg; rw [tb.2, ← u.1, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
    exact slot_xor ⟨σ, hσ⟩ ⟨e.tag, by omega⟩ ⟨c, cn⟩
  · have hc : live e.tag e.arg = none := Option.map_eq_none_iff.1 hx
    rw [hc] at tb
    exact beq_iff_eq.1 tb

/-- **The decoder.** The five words that it writes, for the term at the top of `fSlot`. -/
theorem decode_wp {Q : Mem → Prop} {μ : Mem} (h : Q (decodeMem μ)) : decodeS.wp data Γ rank Q μ :=
  ⟨fun F => ⟨decF F, decode_run data F, decode_view F⟩, h⟩

/-! ## Expressions over numbered words -/

theorem listX_ev {tx : X} {μ : Mem} {t r : Nat} (h663 : μ 663 = 32 * r) (ht : tx.ev data μ = t) (lt : t < 2 ^ 20) (lr : r < 2 ^ 27) :
    (listX tx).ev data μ = 32 * (r + 64 + (t + 64 * (t / 64))) := by
  simp only [listX, X.ev, Fr, Nat.reduceAdd, h663, ht, Nat.reducePow, Nat.reduceMod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega

theorem pack_ev {μ : Mem} {x s w : Nat} (h735 : μ 735 = x) (h670 : μ 670 = s) (h740 : μ 740 = 32 * w) (hx : x < 2 ^ 32) (hs : s < 2 ^ 16) (hw : w < 64) :
    (X.xors [.r 735, .shl (.r 670) (.k 32), .shl (.r 740) (.k 43)]).ev data μ = x + 2 ^ 32 * s + 2 ^ 48 * w := by
  refine Eq.trans ?_ (pack hx hs)
  simp only [X.xors, X.ev, h735, h670, h740, Nat.reducePow, Nat.reduceMod, Nat.shiftLeft_eq]
  congr 2 <;> omega

theorem add_ev {a b : X} {μ : Mem} {x y : Nat} (ha : a.ev data μ = 32 * x) (hb : b.ev data μ = 32 * y) (h : x + y < 2 ^ 64) : (X.add a b).ev data μ = 32 * (x + y) := by
  show (a.ev data μ + b.ev data μ) % 2 ^ 256 = _; rw [ha, hb]; omega
theorem inc_ev {i x : Nat} {μ : Mem} (h : μ i = x) (lt : x < 2 ^ 64) : (X.add (.r i) (.k 1)).ev data μ = x + 1 := by
  show (μ i + 1 % 2 ^ 256) % 2 ^ 256 = _; rw [h]; omega
theorem high_ev {i x : Nat} {μ : Mem} (h : μ i = x) : (X.shr (.r i) (.k 192)).ev data μ = x / 2 ^ 192 := by
  show μ i >>> (192 % 2 ^ 256) = _; rw [h, Nat.shiftRight_eq_div_pow]

/-! ## The tables and the work area -/

/-- The tables of the row weights: a row is `2^a` times its block plus its low part, a word `2^b` times its block plus its low part.
`EH` and `FH` are over the blocks, `G` over the two low parts, the word's below the row's. -/
structure Tab where
  a : Nat
  b : Nat
  EH : Nat → F
  FH : Nat → F
  G : Nat → F

/-- The joint table at a term's low parts. -/
def Tab.g (P : Tab) (e : Ent) : F := P.G (2 ^ P.b * (e.row % 2 ^ P.a) + e.word % 2 ^ P.b)
/-- **The weight of a term.** -/
def Tab.wt (P : Tab) (e : Ent) : F := mul (P.g e) (mul (P.EH (e.row / 2 ^ P.a)) (P.FH (e.word / 2 ^ P.b)))

/-- Where the tables are, in words, and how many entries the two high ones have. -/
structure Lay where
  eH : Nat
  nE : Nat
  fH : Nat
  nF : Nat
  hv : Nat
  g : Nat
  bk : Nat
  seen : Nat
  rt : Nat

structure Lay.Ok (L : Lay) (P : Tab) (N W : Nat) : Prop where
  low : 4096 ≤ L.eH ∧ 4096 ≤ L.fH
  e : L.eH + L.nE ≤ L.hv
  f : L.fH + L.nF ≤ L.hv
  h : L.hv + 64 ≤ L.g
  j : L.g + 2 ^ (P.a + P.b) ≤ L.bk
  b : L.bk + 1536 ≤ L.seen
  s : L.seen + 1536 ≤ L.rt
  top : L.rt + 1536 * 128 ≤ 2 ^ 27
  rows : N ≤ L.nE * 2 ^ P.a
  words : W ≤ L.nF * 2 ^ P.b
  blocks : L.nF ≤ 64

/-- The slots' entries and their sums are apart, and a byte address fits a list entry. -/
structure Room (L : Lay) : Prop where
  low : 4096 ≤ L.seen
  s : L.seen + 1536 ≤ L.rt
  top : L.rt + 1536 * 128 ≤ 2 ^ 27

theorem Lay.Ok.room {L : Lay} {P : Tab} {N W : Nat} (h : L.Ok P N W) : Room L := ⟨by have := Nat.two_pow_pos (P.a + P.b); have := h.low; have := h.e; have := h.h; have := h.j; have := h.b; omega, h.s, h.top⟩

theorem join_lt {a b x y : Nat} (hx : x < 2 ^ a) (hy : y < 2 ^ b) : 2 ^ b * x + y < 2 ^ (a + b) := by
  have : 2 ^ b * (x + 1) ≤ 2 ^ b * 2 ^ a := Nat.mul_le_mul_left _ hx
  rw [Nat.pow_add, Nat.mul_comm (2 ^ a)]; rw [Nat.mul_add] at this; omega

/-! ## A block's sums -/

/-- The sum of the joint table's entries over the terms of a slot and a word block. -/
def psum (P : Tab) (ts : List Ent) (s w : Nat) : F := sumList (ts.map fun e => if e.slot = some s ∧ e.word / 2 ^ P.b = w then P.g e else zero)

theorem psum_snoc (P : Tab) (ts : List Ent) (e : Ent) (s w : Nat) :
    psum P (ts ++ [e]) s w = add (psum P ts s w) (if e.slot = some s ∧ e.word / 2 ^ P.b = w then P.g e else zero) := by
  unfold psum
  rw [List.map_append, sumList_append]
  simp only [List.map_cons, List.map_nil, sumList, LawfulCommRing.add_zero]

theorem psum_zero (P : Tab) (s w : Nat) : ∀ ts : List Ent, (∀ e ∈ ts, ¬ (e.slot = some s ∧ e.word / 2 ^ P.b = w)) → psum P ts s w = zero
  | [], _ => rfl
  | e :: ts, h => by
    show add (if _ then _ else _) (psum P ts s w) = zero
    rw [ite_eq_right (h e List.mem_cons_self), psum_zero P s w ts fun x hx => h x (List.mem_cons_of_mem _ hx), LawfulCommRing.add_zero]

theorem idx_lt {α : Type} {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) : k < l.length := (List.getElem?_eq_some_iff.1 h).1

theorem nodup_idx {α : Type} {l : List α} (nd : l.Nodup) {i j : Nat} {x : α} (h : l[i]? = some x) (g : l[j]? = some x) : i = j :=
  (List.Nodup.getElem?_inj (idx_lt h) nd).1 (h.trans g.symm)

theorem snoc_some {α : Type} {l : List α} {k : Nat} {x y : α} : (l ++ [x])[k]? = some y ↔ l[k]? = some y ∨ (k = l.length ∧ y = x) := by
  rw [List.getElem?_append]
  by_cases q : k < l.length
  · rw [ite_eq_left q]; constructor
    · exact .inl
    · rintro (h | h)
      · exact h
      · omega
  · rw [ite_eq_right q]
    have none : l[k]? = none := List.getElem?_eq_none (by omega)
    rw [none]
    by_cases r : k = l.length
    · subst r; simp [eq_comm]
    · rw [List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)]; simp [r]

/-- Distinct pairs below `n` and `64`. -/
theorem pairs_len {n : Nat} {l : List (Nat × Nat)} (nd : l.Nodup) (h : ∀ p ∈ l, p.1 < n ∧ p.2 < 64) : l.length ≤ 64 * n := by
  have nd' : (l.map fun p => 64 * p.1 + p.2).Nodup := by
    refine List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {p q} hp hq ne e => ne ?_) nd)
    have := (h p hp).2; have := (h q hq).2
    exact Prod.ext (by omega) (by omega)
  have := nd'.length_le_of_subset (l₂ := List.range (64 * n)) fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have := h p hp
    exact List.mem_range.2 (by omega)
  simpa using this

/-- **The work area inside block number `st - 1`**, after its terms `ts`. Slot `ids[k]` has its sums at `rt + 128 k`, the other slots have
none; the list holds the sums `ls` (row of sums, word block) that the block has touched, which carry the stamp `st`. -/
structure Sums (L : Lay) (P : Tab) (st : Nat) (ids : List Nat) (ls : List (Nat × Nat)) (ts : List Ent) (μ : Mem) : Prop where
  nid : μ 731 = ids.length
  nt : μ 666 = ls.length
  idn : ids.Nodup
  idl : ∀ s ∈ ids, s < 1536
  seen0 : ∀ s, s < 1536 → s ∉ ids → μ (L.seen + s) = 0
  seen1 : ∀ k s : Nat, ids[k]? = some s → μ (L.seen + s) = 32 * (L.rt + 128 * k)
  lsn : ls.Nodup
  lsl : ∀ p ∈ ls, p.1 < ids.length ∧ p.2 < 64
  lsw : ∀ p ∈ ls, p.2 < L.nF
  stale : ∀ k w, k < ids.length → w < 64 → (k, w) ∉ ls → μ (L.rt + 128 * k + w) / 2 ^ 192 < st
  live : ∀ k w s : Nat, (k, w) ∈ ls → ids[k]? = some s → μ (L.rt + 128 * k + w) = st * 2 ^ 192 + rep (psum P ts s w)
  entries : ∀ t k w s : Nat, ls[t]? = some (k, w) → ids[k]? = some s → μ (L.rt + 64 + (t + 64 * (t / 64))) = 32 * (L.rt + 128 * k + w) + 2 ^ 32 * s + 2 ^ 48 * w
  cover : ∀ e ∈ ts, ∀ s, e.slot = some s → ∃ k : Nat, ids[k]? = some s ∧ (k, e.word / 2 ^ P.b) ∈ ls

section
variable {L : Lay} {P : Tab} {st : Nat} {ids : List Nat} {ls : List (Nat × Nat)} {ts : List Ent} {μ : Mem}

theorem Sums.same (h : Sums L P st ids ls ts μ) {ν : Mem} (e : ∀ j, j = 731 ∨ j = 666 ∨ L.seen ≤ j → ν j = μ j) (rm : Room L) : Sums L P st ids ls ts ν := by
  obtain ⟨r1, r2, r3⟩ := rm
  exact ⟨(e _ (by omega)).trans h.nid, (e _ (by omega)).trans h.nt, h.idn, h.idl, fun s a b => (e _ (by omega)).trans (h.seen0 s a b), fun k s a => (e _ (by omega)).trans (h.seen1 k s a),
    h.lsn, h.lsl, h.lsw, fun k w a b c => by rw [e _ (by omega)]; exact h.stale k w a b c, fun k w s a b => (e _ (by omega)).trans (h.live k w s a b),
    fun t k w s a b => (e _ (by omega)).trans (h.entries t k w s a b), h.cover⟩

theorem Sums.ids_le (h : Sums L P st ids ls ts μ) : ids.length ≤ 1536 := by
  have := h.idn.length_le_of_subset (l₂ := List.range 1536) fun s hs => List.mem_range.2 (h.idl s hs)
  simpa using this

theorem Sums.cap (h : Sums L P st ids ls ts μ) : ls.length ≤ 64 * ids.length := pairs_len h.lsn h.lsl

theorem Sums.room (h : Sums L P st ids ls ts μ) {k w : Nat} (hk : k < ids.length) (hw : w < 64) (n : (k, w) ∉ ls) : ls.length < 64 * ids.length := by
  have := pairs_len (n := ids.length) (List.nodup_cons.2 ⟨n, h.lsn⟩) fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ ⟨hk, hw⟩) (h.lsl p)
  exact this

/-- A sum that is not listed has no terms. -/
theorem Sums.fresh (h : Sums L P st ids ls ts μ) {k w s : Nat} (hk : ids[k]? = some s) (n : (k, w) ∉ ls) : psum P ts s w = zero :=
  psum_zero P s w ts fun e he ⟨es, ew⟩ => by
    obtain ⟨k', a, b⟩ := h.cover e he s es
    rw [nodup_idx h.idn a hk, ew] at b
    exact n b

/-- **A new slot** takes the next row of sums. -/
theorem Sums.place (h : Sums L P st ids ls ts μ) (rm : Room L) {s : Nat} (hs : s < 1536) (hn : s ∉ ids) (pS : 0 < st) {ν : Mem} (h731 : ν 731 = ids.length + 1) (h666 : ν 666 = μ 666)
    (h1 : ν (L.seen + s) = 32 * (L.rt + 128 * ids.length)) (hz : ∀ w, w < 64 → ν (L.rt + 128 * ids.length + w) = 0)
    (hr : ∀ j, L.seen ≤ j → j ≠ L.seen + s → (j < L.rt + 128 * ids.length ∨ L.rt + 128 * ids.length + 64 ≤ j) → ν j = μ j) : Sums L P st (ids ++ [s]) ls ts ν := by
  obtain ⟨r1, r2, r3⟩ := rm
  have len : (ids ++ [s]).length = ids.length + 1 := by simp
  have cap := h.cap
  have old : ∀ {k x : Nat}, k < ids.length → (ids ++ [s])[k]? = some x → ids[k]? = some x := fun hk e => (snoc_some.1 e).elim id fun q => by omega
  refine ⟨h731.trans len.symm, h666.trans h.nt, ?_, fun x hx => ?_, fun x hx n => ?_, fun k x e => ?_, h.lsn, fun p hp => ?_, h.lsw, fun k w hk hw n => ?_, fun k w x m e => ?_, fun t k w x m e => ?_, fun e he x hx => ?_⟩
  · rw [List.nodup_append]
    exact ⟨h.idn, by simp, fun x hx y hy e => hn (by rw [List.mem_singleton] at hy; rw [← hy, ← e]; exact hx)⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact h.idl x hx
    · rw [List.mem_singleton.1 hx]; exact hs
  · have q : x ≠ s := fun e => n (by rw [e]; simp)
    rw [hr _ (by omega) (by omega) (.inl (by omega))]; exact h.seen0 x hx fun m => n (List.mem_append_left _ m)
  · rcases snoc_some.1 e with e | ⟨rfl, rfl⟩
    · have m := List.mem_of_getElem? e
      have q : x ≠ s := fun q => hn (q ▸ m)
      have := h.idl x m
      rw [hr _ (by omega) (by omega) (.inl (by omega))]; exact h.seen1 k x e
    · exact h1
  · have := h.lsl p hp; rw [len]; omega
  · rw [len] at hk
    by_cases q : k = ids.length
    · rw [q, hz w hw]; simpa using pS
    · rw [hr _ (by omega) (by omega) (.inl (by omega))]; exact h.stale k w (by omega) hw n
  · have := h.lsl _ m
    simp only at this
    rw [hr _ (by omega) (by omega) (.inl (by omega))]; exact h.live k w x m (old this.1 e)
  · have := h.lsl _ (List.mem_of_getElem? m)
    have := idx_lt m
    simp only at *
    rw [hr _ (by omega) (by omega) (.inl (by omega))]; exact h.entries t k w x m (old (by omega) e)
  · obtain ⟨k, a, b⟩ := h.cover e he x hx
    exact ⟨k, snoc_some.2 (.inl a), b⟩

/-- Another slot or word block does not see the term. -/
theorem Sums.off (h : Sums L P st ids ls ts μ) {k w s k' w' s' : Nat} {e : Ent} (hk : ids[k]? = some s) (es : e.slot = some s) (ew : e.word / 2 ^ P.b = w) (hk' : ids[k']? = some s')
    (ne : (k', w') ≠ (k, w)) : psum P (ts ++ [e]) s' w' = psum P ts s' w' := by
  rw [psum_snoc, ite_eq_right, LawfulCommRing.add_zero]
  rintro ⟨a, b⟩
  obtain rfl : s = s' := Option.some.inj (es.symm.trans a)
  exact ne (by rw [nodup_idx h.idn hk' hk, ← b, ew])

/-- **A term of a listed sum.** -/
theorem Sums.old (h : Sums L P st ids ls ts μ) (rm : Room L) {k w s : Nat} {e : Ent} (hk : ids[k]? = some s) (hw : w < 64) (es : e.slot = some s) (ew : e.word / 2 ^ P.b = w)
    (m : (k, w) ∈ ls) {ν : Mem} (v : ν (L.rt + 128 * k + w) = st * 2 ^ 192 + rep (psum P (ts ++ [e]) s w)) (hr : ∀ j, j = 731 ∨ j = 666 ∨ L.seen ≤ j → j ≠ L.rt + 128 * k + w → ν j = μ j) :
    Sums L P st ids ls (ts ++ [e]) ν := by
  obtain ⟨r1, r2, r3⟩ := rm
  have apart : ∀ {k' w'}, w' < 64 → (k', w') ≠ (k, w) → L.rt + 128 * k' + w' ≠ L.rt + 128 * k + w := fun {k' w'} l ne e => ne (Prod.ext (by show k' = k; omega) (by show w' = w; omega))
  refine ⟨(hr _ (by omega) (by omega)).trans h.nid, (hr _ (by omega) (by omega)).trans h.nt, h.idn, h.idl, fun x a b => (hr _ (by omega) (by omega)).trans (h.seen0 x a b),
    fun k' x a => ?_, h.lsn, h.lsl, h.lsw, fun k' w' a b c => ?_, fun k' w' x a b => ?_, fun t k' w' x a b => (hr _ (by omega) (by omega)).trans (h.entries t k' w' x a b), fun e' he x hx => ?_⟩
  · have := h.idl x (List.mem_of_getElem? a)
    exact (hr _ (by omega) (by omega)).trans (h.seen1 k' x a)
  · rw [hr _ (by omega) (apart b fun q => c (q ▸ m))]; exact h.stale k' w' a b c
  · by_cases q : (k', w') = (k, w)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
      obtain rfl : s = x := Option.some.inj (hk.symm.trans b)
      exact v
    · rw [hr _ (by omega) (apart (h.lsl _ a).2 q), h.off hk es ew b q]; exact h.live k' w' x a b
  · rcases List.mem_append.1 he with he | he
    · exact h.cover e' he x hx
    · rw [List.mem_singleton.1 he] at hx ⊢
      obtain rfl : s = x := Option.some.inj (es.symm.trans hx)
      exact ⟨k, hk, ew ▸ m⟩

/-- **The first term of a sum in the block**, which lists it. -/
theorem Sums.new (h : Sums L P st ids ls ts μ) (rm : Room L) {k w s : Nat} {e : Ent} (hk : ids[k]? = some s) (hw : w < 64) (hF : w < L.nF) (es : e.slot = some s) (ew : e.word / 2 ^ P.b = w)
    (n : (k, w) ∉ ls) {ν : Mem} (v : ν (L.rt + 128 * k + w) = st * 2 ^ 192 + rep (psum P (ts ++ [e]) s w)) (h666 : ν 666 = ls.length + 1)
    (hl : ν (L.rt + 64 + (ls.length + 64 * (ls.length / 64))) = 32 * (L.rt + 128 * k + w) + 2 ^ 32 * s + 2 ^ 48 * w)
    (hr : ∀ j, j = 731 ∨ L.seen ≤ j → j ≠ L.rt + 128 * k + w → j ≠ L.rt + 64 + (ls.length + 64 * (ls.length / 64)) → ν j = μ j) :
    Sums L P st ids (ls ++ [(k, w)]) (ts ++ [e]) ν := by
  obtain ⟨r1, r2, r3⟩ := rm
  have apart : ∀ {k' w'}, w' < 64 → (k', w') ≠ (k, w) → L.rt + 128 * k' + w' ≠ L.rt + 128 * k + w := fun {k' w'} l ne e => ne (Prod.ext (by show k' = k; omega) (by show w' = w; omega))
  refine ⟨(hr _ (by omega) (by omega) (by omega)).trans h.nid, h666.trans (by simp), h.idn, h.idl, fun x a b => (hr _ (by omega) (by omega) (by omega)).trans (h.seen0 x a b),
    fun k' x a => ?_, ?_, fun p hp => ?_, fun p hp => ?_, fun k' w' a b c => ?_, fun k' w' x a b => ?_, fun t k' w' x a b => ?_, fun e' he x hx => ?_⟩
  · have := h.idl x (List.mem_of_getElem? a)
    exact (hr _ (by omega) (by omega) (by omega)).trans (h.seen1 k' x a)
  · rw [List.nodup_append]
    exact ⟨h.lsn, by simp, fun x hx y hy e => n (by rw [List.mem_singleton] at hy; rw [← hy, ← e]; exact hx)⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact h.lsl p hp
    · rw [List.mem_singleton.1 hp]; exact ⟨idx_lt hk, hw⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact h.lsw p hp
    · rw [List.mem_singleton.1 hp]; exact hF
  · have q : (k', w') ≠ (k, w) := fun q => c (by rw [q]; simp)
    rw [hr _ (by omega) (apart b q) (by omega)]; exact h.stale k' w' a b fun m => c (List.mem_append_left _ m)
  · by_cases q : (k', w') = (k, w)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
      obtain rfl : s = x := Option.some.inj (hk.symm.trans b)
      exact v
    · have m : (k', w') ∈ ls := (List.mem_append.1 a).elim id fun m => absurd (List.mem_singleton.1 m) q
      have lw : w' < 64 := (h.lsl _ m).2
      rw [hr _ (by omega) (apart lw q) (by omega), h.off hk es ew b q]; exact h.live k' w' x m b
  · rcases snoc_some.1 a with a' | ⟨rfl, a'⟩
    · have := idx_lt a'
      rw [hr _ (by omega) (by omega) (by omega)]; exact h.entries t k' w' x a' b
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj a'
      obtain rfl : s = x := Option.some.inj (hk.symm.trans b)
      exact hl
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨k', a, b⟩ := h.cover e' he x hx
      exact ⟨k', a, List.mem_append_left _ b⟩
    · rw [List.mem_singleton.1 he] at hx ⊢
      obtain rfl : s = x := Option.some.inj (es.symm.trans hx)
      exact ⟨k, hk, by rw [ew]; simp⟩

/-- A term whose op is the zero map. -/
theorem Sums.skip (h : Sums L P st ids ls ts μ) {e : Ent} (es : e.slot = none) : Sums L P st ids ls (ts ++ [e]) μ := by
  have ps : ∀ s w, psum P (ts ++ [e]) s w = psum P ts s w := fun s w => by rw [psum_snoc, es, ite_eq_right (by simp), LawfulCommRing.add_zero]
  refine ⟨h.nid, h.nt, h.idn, h.idl, h.seen0, h.seen1, h.lsn, h.lsl, h.lsw, h.stale, fun k w s a b => by rw [ps]; exact h.live k w s a b, h.entries, fun e' he x hx => ?_⟩
  rcases List.mem_append.1 he with he | he
  · exact h.cover e' he x hx
  · rw [List.mem_singleton.1 he, es] at hx; cases hx

/-- **The next block** has no sums yet. -/
theorem Sums.next (h : Sums L P st ids ls ts μ) (rm : Room L) {ν : Mem} (h666 : ν 666 = 0) (e : ∀ j, j = 731 ∨ L.seen ≤ j → ν j = μ j) : Sums L P (st + 1) ids [] [] ν := by
  obtain ⟨r1, r2, r3⟩ := rm
  refine ⟨(e _ (by omega)).trans h.nid, h666, h.idn, h.idl, fun s a b => (e _ (by omega)).trans (h.seen0 s a b), fun k s a => (e _ (by omega)).trans (h.seen1 k s a),
    List.nodup_nil, fun p hp => by simp at hp, fun p hp => by simp at hp, fun k w a b _ => ?_, fun k w s a => by simp at a, fun t k w s a => by simp at a, fun e he => by simp at he⟩
  rw [e _ (by omega)]
  by_cases q : (k, w) ∈ ls
  · rw [h.live k w _ q (List.getElem?_eq_getElem a)]; have := rep_lt (psum P ts ids[k] w); omega
  · exact Nat.lt_succ_of_lt (h.stale k w a b q)
end

/-! ## The registers -/

/-- Words that the loops may change. -/
def rowD (L : Lay) (i : Nat) : Prop := (128 ≤ i ∧ i ≤ 137) ∨ (181 ≤ i ∧ i ≤ 183) ∨ i = 658 ∨ (666 ≤ i ∧ i ≤ 677) ∨ (705 ≤ i ∧ i ≤ 707) ∨ (731 ≤ i ∧ i ≤ 741) ∨
  (L.hv ≤ i ∧ i < L.hv + 64) ∨ L.bk ≤ i

/-- The registers that hold the layout and the key's bounds: `N` rows, `M` terms, `W` words, offsets at byte `O`, terms at `T`. -/
structure Regs (L : Lay) (P : Tab) (N M W O T : Nat) (μ : Mem) : Prop where
  rows : μ 184 = N
  terms : μ 185 = M
  offs : μ 187 = O
  termsB : μ 188 = T
  eH : μ 189 = 32 * L.eH
  fH : μ 190 = 32 * L.fH
  bk : μ 191 = 32 * L.bk
  words : μ 656 = W
  rt : μ 663 = 32 * L.rt
  seen : μ 664 = 32 * L.seen
  a : μ 725 = P.a
  b : μ 726 = P.b
  g : μ 729 = 32 * L.g
  hv : μ 730 = 32 * L.hv
  bm : μ 742 = 2 ^ P.b - 1

/-- What the work keeps in view: registers and tables. -/
structure Ctx (L : Lay) (P : Tab) (N M W O T : Nat) (μ : Mem) : Prop where
  rg : Regs L P N M W O T μ
  tE : Arr μ L.eH L.nE P.EH
  tF : Arr μ L.fH L.nF P.FH
  tG : Arr μ L.g (2 ^ (P.a + P.b)) P.G

theorem Ctx.same {L : Lay} {P : Tab} {N M W O T : Nat} {μ ν : Mem} (h : Ctx L P N M W O T μ) (lay : L.Ok P N W) (s : Same (rowD L) μ ν) : Ctx L P N M W O T ν := by
  obtain ⟨⟨l1, l2⟩, l3, l4, l5, l6, l7, l8, l9, -, -, -⟩ := lay
  have := Nat.two_pow_pos (P.a + P.b)
  have k : ∀ i, (184 ≤ i ∧ i ≤ 191) ∨ i = 656 ∨ (663 ≤ i ∧ i ≤ 664) ∨ (725 ≤ i ∧ i ≤ 730) ∨ i = 742 → ν i = μ i := fun i hi => s i (by simp only [rowD]; omega)
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩, t1, t2, t3⟩ := h
  exact ⟨⟨(k _ (by decide)).trans r1, (k _ (by decide)).trans r2, (k _ (by decide)).trans r3, (k _ (by decide)).trans r4, (k _ (by decide)).trans r5, (k _ (by decide)).trans r6, (k _ (by decide)).trans r7,
    (k _ (by decide)).trans r8, (k _ (by decide)).trans r9, (k _ (by decide)).trans r10, (k _ (by decide)).trans r11, (k _ (by decide)).trans r12, (k _ (by decide)).trans r13, (k _ (by decide)).trans r14,
    (k _ (by decide)).trans r15⟩, t1.same s fun i hi => by simp only [rowD]; omega, t2.same s fun i hi => by simp only [rowD]; omega, t3.same s fun i hi => by simp only [rowD]; omega⟩

/-! ## One turn -/

/-- The slot's sums are in place. -/
theorem place_wp {L : Lay} {P : Tab} {st s : Nat} {ids : List Nat} {ls : List (Nat × Nat)} {ts : List Ent} {μ : Mem} {Q : Mem → Prop} (rm : Room L) (hS : Sums L P st ids ls ts μ) (pS : 0 < st)
    (hs : s < 1536) (h663 : μ 663 = 32 * L.rt) (h705 : μ 705 = 32 * (L.seen + s)) (h735 : μ 735 = μ (L.seen + s))
    (h : ∀ ν ids', ∀ k : Nat, Sums L P st ids' ls ts ν → ids'[k]? = some s → ν 735 = 32 * (L.rt + 128 * k) → Same (fun j => j = 731 ∨ j = 735 ∨ L.seen ≤ j) μ ν → Q ν) :
    placeS.wp data Γ rank Q μ := by
  have rm' := rm
  obtain ⟨r1, r2, r3⟩ := rm'
  simp only [placeS, S.up, X.inc, Fr, Nat.reduceAdd]
  refine wp_when (μ (L.seen + s) = 0) (by oks) (isz_ev (show (X.r 735).ev data μ = _ from h735)) (fun z => ?_) fun nz => ?_
  · have hn : s ∉ ids := fun m => by
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 m
      have := hS.seen1 k s hk; omega
    have len : ids.length + 1 ≤ 1536 := by
      have nd : (s :: ids).Nodup := List.nodup_cons.2 ⟨hn, hS.idn⟩
      have := nd.length_le_of_subset (l₂ := List.range 1536) fun x hx => List.mem_range.2 ((List.mem_cons.1 hx).elim (fun e => e ▸ hs) (hS.idl x))
      simpa using this
    simp only [wp_cons, wp_one]
    refine wp_set (x := 32 * (L.rt + 128 * ids.length)) (by decide) (by oks) ?_ ?_
    · show (μ 663 + (μ 731 <<< (12 % 2 ^ 256)) % 2 ^ 256) % 2 ^ 256 = _
      rw [h663, hS.nid]; simp only [Nat.reducePow, Nat.reduceMod, Nat.shiftLeft_eq]; omega
    refine wp_set (x := ids.length + 1) (by decide) (by oks) (inc_ev (by mem; exact hS.nid) (by omega)) ?_
    refine wp_store (p := L.seen + s) (x := 32 * (L.rt + 128 * ids.length)) (by oks) (by oks) (by show put _ _ _ _ = _; mem; exact h705) (by show put _ _ _ _ = _; mem) ?_
    refine wp_zero (p := L.rt + 128 * ids.length) (by decide) (by decide) (by mem) ?_
    refine h _ (ids ++ [s]) ids.length (hS.place rm hs hn pS ?_ ?_ ?_ (fun w hw => ?_) fun j a b c => ?_) (snoc_some.2 (.inr ⟨rfl, rfl⟩)) ?_ fun j hj => ?_
    · mem
    · mem
    · mem
    · mem
    · mem
    · mem
    · have hj' : ¬ (j = 731 ∨ j = 735 ∨ L.seen ≤ j) := hj
      mem
  · have m : s ∈ ids := Classical.byContradiction fun n => nz (hS.seen0 s hs n)
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 m
    exact h μ ids k hS hk (h735.trans (hS.seen1 k s hk)) (Same.refl _ _)

/-- **A term is added** to the sum of its slot and word block. -/
theorem add_wp {L : Lay} {P : Tab} {st s w q y : Nat} {ids : List Nat} {ls : List (Nat × Nat)} {ts : List Ent} {e : Ent} {ξ : Mem} {Q : Mem → Prop} (rm : Room L)
    (hS : Sums L P st ids ls ts ξ) (pS : 0 < st) (st64 : st < 2 ^ 64) (hs : s < 1536) (hw : w < 64) (hF : w < L.nF) (es : e.slot = some s) (ew : e.word / 2 ^ P.b = w)
    (h663 : ξ 663 = 32 * L.rt) (h664 : ξ 664 = 32 * L.seen) (h670 : ξ 670 = s) (h740 : ξ 740 = 32 * w) (h741 : ξ 741 = 32 * y) (h733 : ξ 733 = 32 * q) (h732 : ξ 732 = st)
    (g1 : 4096 ≤ q + y) (g2 : q + y < L.seen) (hg : ξ (q + y) = rep (P.g e))
    (h : ∀ ν ids' ls', Sums L P st ids' ls' (ts ++ [e]) ν → Same (fun j => j = 666 ∨ j = 705 ∨ j = 731 ∨ j = 735 ∨ j = 736 ∨ L.seen ≤ j) ξ ν → Q ν) : addS.wp data Γ rank Q ξ := by
  have rm' := rm
  obtain ⟨r1, r2, r3⟩ := rm'
  simp only [addS, listS, wp_cons, wp_one, S.up, X.inc, Fr, Nat.reduceAdd]
  refine wp_set (x := 32 * (L.seen + s)) (by decide) (by oks) (adr_ev (p := L.seen) (k := s) h664 h670 (by omega)) ?_
  refine wp_set (x := ξ (L.seen + s)) (by decide) (m_ok (p := L.seen + s) (by oks) (put_same _ _ _)) (by rw [m_ev (p := L.seen + s) (by exact put_same _ _ _)]; mem) ?_
  refine place_wp (s := s) rm (hS.same (fun j hj => by mem) rm) pS hs (by mem; exact h663) (by mem) (by mem) fun ν ids' k hS' hk e735 sm => ?_
  have f : ∀ j, j ≠ 705 → j ≠ 731 → j ≠ 735 → j < L.seen → ν j = ξ j := fun j a b c d => by rw [sm j (by omega)]; mem
  have kl := idx_lt hk
  have il := hS'.ids_le
  have cp := hS'.cap
  refine wp_set (x := 32 * (L.rt + 128 * k + w)) (by decide) (by oks) (add_ev (x := L.rt + 128 * k) (y := w) e735 ((f 740 (by decide) (by decide) (by decide) (by omega)).trans h740) (by omega)) ?_
  refine wp_set (x := ν (L.rt + 128 * k + w)) (by decide) (m_ok (p := L.rt + 128 * k + w) (by oks) (put_same _ _ _)) (by rw [m_ev (p := L.rt + 128 * k + w) (by exact put_same _ _ _)]; mem) ?_
  -- the sum with the term's entry of the joint table
  have val : ∀ ζ : Mem, ζ 736 = st * 2 ^ 192 + rep (psum P ts s w) → ζ 733 = 32 * q → ζ 741 = 32 * y → ζ (q + y) = rep (P.g e) →
      (X.xor (.r 736) (.m (.add (.r 733) (.r 741)))).ok data ζ ∧ (X.xor (.r 736) (.m (.add (.r 733) (.r 741)))).ev data ζ = st * 2 ^ 192 + rep (psum P (ts ++ [e]) s w) := fun ζ a b c d => by
    have ad : (X.add (.r 733) (.r 741)).ev data ζ = 32 * (q + y) := add_ev b c (by omega)
    refine ⟨⟨by oks, m_ok (by oks) ad⟩, ?_⟩
    show ζ 736 ^^^ (X.m (.add (.r 733) (.r 741))).ev data ζ = _
    rw [m_ev ad, a, d, stamped (rep_lt _) (rep_lt _), ← rep_add, psum_snoc, ite_eq_left ⟨es, ew⟩]
  refine wp_when (¬ ν (L.rt + 128 * k + w) / 2 ^ 192 = st) (by oks)
    (ne_ev (high_ev (put_same _ _ _)) (show put _ _ _ 732 = st by mem; exact (f 732 (by decide) (by decide) (by decide) (by omega)).trans h732)) (fun new => ?_) fun old => ?_
  · have nl : (k, w) ∉ ls := fun m => new (by rw [hS'.live k w s m hk]; have := rep_lt (psum P ts s w); omega)
    have rl := hS'.room kl hw nl
    have pz : rep (psum P ts s w) = 0 := by rw [hS'.fresh hk nl, rep_zero]
    simp only [wp_cons, wp_one]
    refine wp_set (x := st * 2 ^ 192) (by decide) (by oks) ?_ ?_
    · show (put _ _ _ 732 <<< (192 % 2 ^ 256)) % 2 ^ 256 = _
      mem
      rw [(f 732 (by decide) (by decide) (by decide) (by omega)).trans h732]; simp only [Nat.reducePow, Nat.reduceMod, Nat.shiftLeft_eq]; omega
    refine wp_store (p := L.rt + 64 + (ls.length + 64 * (ls.length / 64))) (x := 32 * (L.rt + 128 * k + w) + 2 ^ 32 * s + 2 ^ 48 * w) (by oks) (by oks)
      (listX_ev (by mem; exact (f 663 (by decide) (by decide) (by decide) (by omega)).trans h663) (show put _ _ _ 666 = _ by mem; exact hS'.nt) (by omega) (by omega))
      (pack_ev (by mem) (by mem; exact (f 670 (by decide) (by decide) (by decide) (by omega)).trans h670) (by mem; exact (f 740 (by decide) (by decide) (by decide) (by omega)).trans h740)
        (by omega) (by omega) hw) ?_
    refine wp_set (x := ls.length + 1) (by decide) (by oks) (inc_ev (by mem; exact hS'.nt) (by omega)) ?_
    refine wp_store' (p := L.rt + 128 * k + w) (by oks) (by show put _ _ _ 735 = _; mem) (val _ (by mem; rw [pz, Nat.add_zero]) (by mem; exact (f 733 (by decide) (by decide) (by decide) (by omega)).trans h733)
      (by mem; exact (f 741 (by decide) (by decide) (by decide) (by omega)).trans h741) (by mem; exact (f _ (by omega) (by omega) (by omega) (by omega)).trans hg)) ?_
    refine h _ ids' (ls ++ [(k, w)]) (hS'.new rm hk hw hF es ew nl (by mem) (by mem) (by mem) fun j a b c => by mem) fun j hj => ?_
    have hj' : ¬ (j = 666 ∨ j = 705 ∨ j = 731 ∨ j = 735 ∨ j = 736 ∨ L.seen ≤ j) := hj
    mem; exact f j (by omega) (by omega) (by omega) (by omega)
  · have old : ν (L.rt + 128 * k + w) / 2 ^ 192 = st := Classical.not_not.1 old
    have m : (k, w) ∈ ls := Classical.byContradiction fun n => by have := hS'.stale k w kl hw n; omega
    refine wp_store' (p := L.rt + 128 * k + w) (by oks) (by show put _ _ _ 735 = _; mem) (val _ (by mem; exact hS'.live k w s m hk) (by mem; exact (f 733 (by decide) (by decide) (by decide) (by omega)).trans h733)
      (by mem; exact (f 741 (by decide) (by decide) (by decide) (by omega)).trans h741) (by mem; exact (f _ (by omega) (by omega) (by omega) (by omega)).trans hg)) ?_
    refine h _ ids' ls (hS'.old rm hk hw es ew m (by mem) fun j a b => by mem) fun j hj => ?_
    have hj' : ¬ (j = 666 ∨ j = 705 ∨ j = 731 ∨ j = 735 ∨ j = 736 ∨ L.seen ≤ j) := hj
    mem; exact f j (by omega) (by omega) (by omega) (by omega)

/-- The words that a term changes. -/
def termD (L : Lay) (j : Nat) : Prop := j = 183 ∨ j = 666 ∨ j = 670 ∨ j = 671 ∨ j = 705 ∨ j = 731 ∨ j = 735 ∨ j = 736 ∨ (738 ≤ j ∧ j ≤ 741) ∨ L.seen ≤ j

/-- **One term.** Its checks pass, and it is in its slot's sum for its word block. -/
theorem term_wp {L : Lay} {P : Tab} {N M W O T st i σ p : Nat} {ids : List Nat} {ls : List (Nat × Nat)} {ts : List Ent} {ξ : Mem} {Q : Mem → Prop} (hrank : fnReject < rank) (lay : L.Ok P N W)
    (cx : Ctx L P N M W O T ξ) (hS : Sums L P st ids ls ts ξ) (pS : 0 < st) (st64 : st < 2 ^ 64) (hσ : σ < 3) (hp : p < 2 ^ 64) (h183 : ξ 183 = p) (h676 : ξ 676 = σ * 512) (h732 : ξ 732 = st)
    (h733 : ξ 733 = 32 * (L.g + 2 ^ P.b * (i % 2 ^ P.a)))
    (h : ∀ ν ids' ls', (entAt data i σ p).Ok W → Sums L P st ids' ls' (ts ++ [entAt data i σ p]) ν → ν 183 = p + 6 → Same (termD L) ξ ν → Q ν) : termS.wp data Γ rank Q ξ := by
  have rm := lay.room
  obtain ⟨r1, r2, r3⟩ := lay.room
  have rg := cx.rg
  simp only [termS, wp_cons, wp_one, R, Fr, Nat.reduceAdd]
  let s := wordAt' data p
  let e := entAt data i σ p
  refine wp_set (x := s) (by decide) (by oks) (by show wordAt' data (ξ 183) = _; rw [h183]) (decode_wp ?_)
  have wd : decW s = e.word := by show _ = (_ ||| _); rw [Nat.and_comm]; rfl
  generalize hζ : decodeMem (put ξ 671 s) = ζ
  have z739 : ζ 739 = decOk W s := by rw [← hζ]; simp only [decodeMem, Fr, Nat.reduceAdd]; mem; rw [rg.words]
  have z738 : ζ 738 = decLive (decV s) := by rw [← hζ]; simp only [decodeMem, Fr, Nat.reduceAdd]; mem
  have z670 : ζ 670 = decArg (σ * 512) (decV s) := by rw [← hζ]; simp only [decodeMem, Fr, Nat.reduceAdd]; mem; rw [h676]
  have z740 : ζ 740 = ((e.word >>> P.b) <<< 5) % 2 ^ 256 := by rw [← hζ]; simp only [decodeMem, Fr, Nat.reduceAdd]; mem; rw [rg.b, wd]
  have z741 : ζ 741 = (((2 ^ P.b - 1) &&& e.word) <<< 5) % 2 ^ 256 := by rw [← hζ]; simp only [decodeMem, Fr, Nat.reduceAdd]; mem; rw [rg.bm, wd]
  have zk : ∀ j, j ≠ 670 → j ≠ 671 → j ≠ 738 → j ≠ 739 → j ≠ 740 → j ≠ 741 → ζ j = ξ j := fun j a b c d f g => by
    rw [← hζ]; simp only [decodeMem, Fr, Nat.reduceAdd]; mem
  clear hζ
  refine ⟨hrank, by decide, by oks, fun ok => ?_⟩
  have ok : decOk W s ≠ 0 := z739 ▸ ok
  obtain ⟨ek, sl, sn⟩ := decode_ok (data := data) (i := i) ok hσ
  have hS1 : Sums L P st ids ls ts ζ := hS.same (fun j hj => zk j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rm
  -- the cursor
  have step : ∀ ν ids' ls', Sums L P st ids' ls' (ts ++ [e]) ν → Same (fun j => j = 666 ∨ j = 670 ∨ j = 671 ∨ j = 705 ∨ j = 731 ∨ j = 735 ∨ j = 736 ∨ (738 ≤ j ∧ j ≤ 741) ∨ L.seen ≤ j) ξ ν →
      (S.set 183 (.add (.r 183) (.k 6))).wp data Γ rank Q ν := fun ν ids' ls' r sm => by
    refine wp_set (x := p + 6) (by decide) (by oks) (by show (ν 183 + 6 % 2 ^ 256) % 2 ^ 256 = _; rw [sm 183 (by omega), h183]; omega) ?_
    refine h _ ids' ls' ek (r.same (fun j hj => by mem) rm) (put_same _ _ _) fun j hj => ?_
    simp only [termD] at hj
    mem; exact sm j (by omega)
  refine ⟨by oks, fun hn => ?_, fun hz => ?_⟩
  · have hn : ζ 738 ≠ 0 := hn
    cases hs : e.slot with
    | none => exact absurd (z738.trans (sn hs)) hn
    | some x =>
      have x1536 := slot_lt ek hσ hs
      have wF : e.word / 2 ^ P.b < L.nF := by
        refine Nat.div_lt_of_lt_mul ?_
        rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le ek.word lay.words
      have low : e.word % 2 ^ P.b < 2 ^ P.b := Nat.mod_lt _ (Nat.two_pow_pos _)
      have jl := join_lt (Nat.mod_lt i (Nat.two_pow_pos P.a)) low
      have l1 := lay.low; have l2 := lay.e; have l3 := lay.h; have l4 := lay.j; have l5 := lay.b
      refine add_wp (e := e) (s := x) (w := e.word / 2 ^ P.b) (q := L.g + 2 ^ P.b * (i % 2 ^ P.a)) (y := e.word % 2 ^ P.b) rm hS1 pS st64 x1536 (Nat.lt_of_lt_of_le wF lay.blocks) wF hs rfl
        ((zk 663 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans rg.rt) ((zk 664 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans rg.seen)
        (z670.trans (sl x hs).2) ?_ ?_ ((zk 733 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h733)
        ((zk 732 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h732) (by omega) (by omega) ?_ fun ν ids' ls' r sm => step ν ids' ls' r fun j hj => ?_
      · have := lay.blocks
        rw [z740, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
      · rw [z741, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]; omega
      · rw [zk _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), Nat.add_assoc]
        exact cx.tG _ jl
      · have hj' : ¬ (j = 666 ∨ j = 670 ∨ j = 671 ∨ j = 705 ∨ j = 731 ∨ j = 735 ∨ j = 736 ∨ (738 ≤ j ∧ j ≤ 741) ∨ L.seen ≤ j) := hj
        rw [sm j (by omega)]; exact zk j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have hz : ζ 738 = 0 := hz
    have hs : e.slot = none := by
      cases hs : e.slot with
      | none => rfl
      | some x => rw [z738, (sl x hs).1] at hz; cases hz
    exact step ζ ids ls (hS1.skip hs) fun j hj => zk j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
end

#assert_std_axioms decode_wp decode_ok place_wp add_wp term_wp

end Dreggference.Evm.KeccakSlab.Run
