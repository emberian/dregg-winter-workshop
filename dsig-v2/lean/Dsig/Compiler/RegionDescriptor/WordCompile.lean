import Dsig.Tactics.StdAxioms
import Dsig.Compiler.RegionDescriptor.WordWitness
import Dsig.Compiler.RegionDescriptor.CompileBit

/-! # `Dsig.Compiler.RegionDescriptor.WordCompile` — regions to a word-level descriptor

`compileRegionW r` is the word descriptor of `r : Region a b`: one row per input word, two
constant rows (`0` and `1`), one row per `add`, `sub`, `ltu`, `mul`, `and`, `or`, `xor`, constant
and `gamma` output, two rows per `eq`/`ne` (a difference and a zero test) and per shift by
`0 < k < 64` (the constant `2^k` or `2^(64 − k)` and a product row), no row for a shift by `0`
or by `64` or more, and one public copy row per output word.

`Region.WordBackendOk` is what this backend lowers; every `BOp` is lowered, so it is `IsWord`
(`Region.wordBackendOk_iff_isWord`).

* `compileRegionW_sound`: a satisfying assignment for the statement of `ins` and `outs` forces
  `outs = r.eval ins`.
* `compileRegionW_complete`: `regionWitnessW r ins` satisfies the statement of `ins` and
  `r.eval ins`.
* `compileRegionW_valid`: the descriptor passes `validateDescriptor`.

All three are for `WordBackendOk` regions with `regionCostW r ≤ 2 ^ 24`. -/

namespace Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-- The operations the word backend lowers: `BOp.IsWord` (every operation except `div`/`rem`). -/
def BOp.WordOk : BOp → Prop := BOp.IsWord

/-- Word regions whose primitive operations the word backend lowers. -/
def Region.WordBackendOk : {a b : Nat} → Region a b → Prop
  | _, _, .prim op => op.WordOk
  | _, _, .const c => c < W64
  | _, _, .wire _ => True
  | _, _, .seq f g => f.WordBackendOk ∧ g.WordBackendOk
  | _, _, .par f g => f.WordBackendOk ∧ g.WordBackendOk
  | _, _, .gamma t e => t.WordBackendOk ∧ e.WordBackendOk
  | _, _, .theta _ body => body.WordBackendOk
  | _, _, .matVec _ _ _ => False
  | _, _, .hadamard _ => False
  | _, _, .lut _ => False
  | _, _, .optic _ _ => False

def BOp.wordOkB : BOp → Bool
  | .div | .rem => false
  | _ => true

theorem BOp.wordOkB_iff (op : BOp) : op.wordOkB = true ↔ op.WordOk := by
  cases op <;> simp [BOp.wordOkB, BOp.WordOk, BOp.IsWord]

/-- `WordBackendOk` as a computation, for an emitter choosing the backend. -/
def Region.wordBackendOkB : {a b : Nat} → Region a b → Bool
  | _, _, .prim op => op.wordOkB
  | _, _, .const c => decide (c < W64)
  | _, _, .wire _ => true
  | _, _, .seq f g => f.wordBackendOkB && g.wordBackendOkB
  | _, _, .par f g => f.wordBackendOkB && g.wordBackendOkB
  | _, _, .gamma t e => t.wordBackendOkB && e.wordBackendOkB
  | _, _, .theta _ body => body.wordBackendOkB
  | _, _, .matVec _ _ _ => false
  | _, _, .hadamard _ => false
  | _, _, .lut _ => false
  | _, _, .optic _ _ => false

theorem Region.wordBackendOkB_iff : ∀ {a b : Nat} (r : Region a b),
    r.wordBackendOkB = true ↔ r.WordBackendOk
  | _, _, .prim op => BOp.wordOkB_iff op
  | _, _, .const _ => by simp [Region.wordBackendOkB, Region.WordBackendOk]
  | _, _, .wire _ => by simp [Region.wordBackendOkB, Region.WordBackendOk]
  | _, _, .seq f g => by
    simp [Region.wordBackendOkB, Region.WordBackendOk, wordBackendOkB_iff f, wordBackendOkB_iff g]
  | _, _, .par f g => by
    simp [Region.wordBackendOkB, Region.WordBackendOk, wordBackendOkB_iff f, wordBackendOkB_iff g]
  | _, _, .gamma t e => by
    simp [Region.wordBackendOkB, Region.WordBackendOk, wordBackendOkB_iff t, wordBackendOkB_iff e]
  | _, _, .theta _ body => by
    simp [Region.wordBackendOkB, Region.WordBackendOk, wordBackendOkB_iff body]
  | _, _, .matVec _ _ _ => by simp [Region.wordBackendOkB, Region.WordBackendOk]
  | _, _, .hadamard _ => by simp [Region.wordBackendOkB, Region.WordBackendOk]
  | _, _, .lut _ => by simp [Region.wordBackendOkB, Region.WordBackendOk]
  | _, _, .optic _ _ => by simp [Region.wordBackendOkB, Region.WordBackendOk]

instance {a b : Nat} (r : Region a b) : Decidable r.WordBackendOk :=
  decidable_of_iff _ (Region.wordBackendOkB_iff r)

/-- The word backend lowers every word region. -/
theorem Region.wordBackendOk_iff_isWord : ∀ {a b : Nat} (r : Region a b), r.WordBackendOk ↔ r.IsWord
  | _, _, .prim _ => Iff.rfl
  | _, _, .const _ => Iff.rfl
  | _, _, .wire _ => Iff.rfl
  | _, _, .seq f g => and_congr (wordBackendOk_iff_isWord f) (wordBackendOk_iff_isWord g)
  | _, _, .par f g => and_congr (wordBackendOk_iff_isWord f) (wordBackendOk_iff_isWord g)
  | _, _, .gamma t e => and_congr (wordBackendOk_iff_isWord t) (wordBackendOk_iff_isWord e)
  | _, _, .theta _ body => wordBackendOk_iff_isWord body
  | _, _, .matVec _ _ _ => Iff.rfl
  | _, _, .hadamard _ => Iff.rfl
  | _, _, .lut _ => Iff.rfl
  | _, _, .optic _ _ => Iff.rfl

/-! ## From a checked word region back to its Pancake source -/

theorem lowerExp_constsOk {k : Nat} : ∀ e : PureExp k,
    (lowerExp e).WordBackendOk → e.constsOk
  | .const _, h => h.2
  | .var _, _ => trivial
  | .bin _ a b, h =>
    ⟨h.2.2, lowerExp_constsOk a h.2.1.1, lowerExp_constsOk b h.2.1.2⟩

theorem lowerPan_constsOk {k : Nat} : ∀ st : PureStmt k,
    (lowerPanToRegion st).WordBackendOk → st.constsOk
  | .assign _ e, h => lowerExp_constsOk e h.2.1.2
  | .seq a b, h => ⟨lowerPan_constsOk a h.1, lowerPan_constsOk b h.2⟩
  | .ite c t e, h =>
    ⟨lowerExp_constsOk c h.2.1.2, lowerPan_constsOk t h.2.2.1, lowerPan_constsOk e h.2.2.2⟩
  | .rep _ body, h => lowerPan_constsOk body h

/-- Even a loop whose body emits no gates needs a counter in the source program.
The row count cannot bound that counter. -/
def PureStmt.maxReps {k : Nat} : PureStmt k → Nat
  | .assign _ _ => 0
  | .seq a b => max a.maxReps b.maxReps
  | .ite _ t e => max t.maxReps e.maxReps
  | .rep n b => max n b.maxReps

theorem PureStmt.repsOk_of_max {k : Nat} : ∀ st : PureStmt k, st.maxReps < W64 → st.repsOk
  | .assign _ _, _ => trivial
  | .seq a b, h => by
    simp only [maxReps, Nat.max_lt] at h
    exact ⟨a.repsOk_of_max h.1, b.repsOk_of_max h.2⟩
  | .ite _ t e, h => by
    simp only [maxReps, Nat.max_lt] at h
    exact ⟨t.repsOk_of_max h.1, e.repsOk_of_max h.2⟩
  | .rep _ b, h => by
    simp only [maxReps, Nat.max_lt] at h
    exact ⟨h.1, b.repsOk_of_max h.2⟩

theorem lowerExp_wf {k : Nat} : ∀ e : PureExp k, e.constsOk → (lowerExp e).wf
  | .const _, h => ⟨trivial, h⟩
  | .var _, _ => trivial
  | .bin _ a b, h => ⟨trivial, ⟨lowerExp_wf a h.2.1, lowerExp_wf b h.2.2⟩, trivial⟩

theorem lowerPan_wf {k : Nat} : ∀ st : PureStmt k, st.constsOk → st.repsOk → (lowerPanToRegion st).wf
  | .assign _ e, h, _ => ⟨trivial, ⟨trivial, lowerExp_wf e h⟩, trivial⟩
  | .seq a b, h, r => ⟨lowerPan_wf a h.1 r.1, lowerPan_wf b h.2 r.2⟩
  | .ite c t e, h, r => ⟨trivial, ⟨trivial, lowerExp_wf c h.1⟩,
      lowerPan_wf t h.2.1 r.1, lowerPan_wf e h.2.2 r.2⟩
  | .rep _ b, h, r => ⟨r.1, lowerPan_wf b h r.2⟩

end Dsig.Compiler.PanCatenaWeld

namespace Dsig.Compiler.RegionDescriptor

open Dsig.Piop
open Dsig.Ir
open Dsig.Compiler.PanCatenaWeld
open Dsig.Category

set_option autoImplicit false

/-- Wires carrying `0` and `1`. -/
structure WConsts where
  zero : Nat
  one : Nat

def WConstsR (pin : Nat → Nat) (gs : Ws) (k : WConsts) : Prop :=
  WireR pin gs k.zero 0 ∧ WireR pin gs k.one 1

theorem WConstsR.mono {pin : Nat → Nat} {gs gs' : Ws} {k : WConsts} (h : WConstsR pin gs k)
    (s : WStep gs gs') : WConstsR pin gs' k := ⟨h.1.mono s, h.2.mono s⟩

/-- A vector of word wires. -/
abbrev WWires (n : Nat) : Type := Fin n → Nat

section
variable {pin : Nat → Nat}

theorem wgate_length (g : WGate) (gs : Ws) : (wgate g gs).2.length = gs.length + 1 := by
  simp [wgate]

theorem wgate2_spec {gs : Ws} {x y a b : Nat} (g : Nat → Nat → WGate) (op : BOp)
    (hg : ∀ x y acc, (g x y).val pin acc = evalBOp op (acc.getD x 0) (acc.getD y 0))
    (hwf : ∀ x y r, x < r → y < r → (g x y).WFAt r) (hn : ∀ x y, g x y ≠ WGate.inp)
    (hx : WireR pin gs x a) (hy : WireR pin gs y b) :
    WStep gs (wgate (g x y) gs).2 ∧ WireR pin (wgate (g x y) gs).2 (wgate (g x y) gs).1 (evalBOp op a b) :=
  ⟨wgate_step (hwf x y _ hx.1 hy.1) (hn x y),
    (wgate_wireR pin _ gs).cast (by rw [hg, ← hx.2, ← hy.2]; rfl)⟩

theorem wmux_spec {gs : Ws} {z x y vz a b : Nat} (hz : WireR pin gs z vz) (hx : WireR pin gs x a)
    (hy : WireR pin gs y b) :
    WStep gs (wgate (.mux z x y) gs).2 ∧
      WireR pin (wgate (.mux z x y) gs).2 (wgate (.mux z x y) gs).1 (if vz ≠ 0 then a else b) :=
  ⟨wgate_step ⟨hz.1, hx.1, hy.1⟩ (by simp),
    (wgate_wireR pin _ gs).cast (by simp only [WGate.val]; rw [← hz.2, ← hx.2, ← hy.2]; rfl)⟩

theorem eq_of_sub (a b : Nat) :
    (if evalBOp .sub a b ≠ 0 then 0 else 1) = evalBOp .eq a b ∧
      (if evalBOp .sub a b ≠ 0 then 1 else 0) = evalBOp .ne a b := by
  simp only [evalBOp, W64]
  constructor <;> by_cases h : a % 18446744073709551616 = b % 18446744073709551616 <;> simp [h] <;> omega

theorem notLower_of_ltu (a b : Nat) :
    (if evalBOp .ltu a b ≠ 0 then 0 else 1) = evalBOp .notLower a b := by
  simp only [evalBOp, W64]
  by_cases h : a % 18446744073709551616 < b % 18446744073709551616
  · have h' : ¬ (b % 18446744073709551616 ≤ a % 18446744073709551616) := by omega
    simp [h, h']
  · have h' : b % 18446744073709551616 ≤ a % 18446744073709551616 := by omega
    simp [h, h']

/-- The gates of one operation on two word wires. A shift by `0 < k < 64` multiplies by the
constant `2^k` (`shl`, low word) or `2^(64 − k)` (`lsr`, high word of the 128-bit product); `asr`
adds the high-bit sign-fill mask when `x ≥ 2^63`; a shift by `0` is the operand. -/
private def wprimWith {σ : Type} (emit : WGate → σ → Nat × σ) (k : WConsts) :
    BOp → Nat → Nat → σ → Nat × σ
  | .add, x, y, gs => emit (.add x y) gs
  | .sub, x, y, gs => emit (.sub x y) gs
  | .ltu, x, y, gs => emit (.ltu x y) gs
  | .notLower, x, y, gs => let c := emit (.ltu x y) gs; emit (.mux c.1 k.zero k.one) c.2
  | .mul, x, y, gs => emit (.mul x y) gs
  | .div, _, _, gs | .rem, _, _, gs => (k.zero, gs)
  | .and, x, y, gs => emit (.and x y) gs
  | .or, x, y, gs => emit (.or x y) gs
  | .xor, x, y, gs => emit (.xor x y) gs
  | .eq, x, y, gs => let d := emit (.sub x y) gs; emit (.mux d.1 k.zero k.one) d.2
  | .ne, x, y, gs => let d := emit (.sub x y) gs; emit (.mux d.1 k.one k.zero) d.2
  | .shl n, x, _, gs =>
    if n = 0 then (x, gs) else if 64 ≤ n then (k.zero, gs)
    else let c := emit (.const (2 ^ n)) gs; emit (.mul x c.1) c.2
  | .lsr n, x, _, gs =>
    if n = 0 then (x, gs) else if 64 ≤ n then (k.zero, gs)
    else let c := emit (.const (2 ^ (64 - n))) gs; emit (.mulh x c.1) c.2
  | .asr n, x, _, gs =>
    if n = 0 then (x, gs)
    else if 64 ≤ n then
      let s := emit (.const 9223372036854775808) gs
      let nonneg := emit (.ltu x s.1) s.2
      let ones := emit (.const 18446744073709551615) nonneg.2
      emit (.mux nonneg.1 k.zero ones.1) ones.2
    else
      let c := emit (.const (2 ^ (64 - n))) gs
      let shifted := emit (.mulh x c.1) c.2
      let s := emit (.const 9223372036854775808) shifted.2
      let nonneg := emit (.ltu x s.1) s.2
      let mask := emit (.const (W64 - 2 ^ (64 - n))) nonneg.2
      let fill := emit (.add shifted.1 mask.1) mask.2
      emit (.mux nonneg.1 shifted.1 fill.1) fill.2

def wprimG (k : WConsts) : BOp → Nat → Nat → Ws → Nat × Ws := wprimWith wgate k

def wprimCost : BOp → Nat
  | .add | .sub | .ltu | .mul | .and | .or | .xor => 1
  | .notLower | .eq | .ne | .shl _ | .lsr _ => 2
  | .asr _ => 7
  | .div | .rem => 0

theorem shl_val (a n : Nat) (h64 : n < 64) :
    evalBOp .mul a (2 ^ n % W64) = evalBOp (.shl n) a 0 := by
  have : 2 ^ n < W64 := Nat.pow_lt_pow_right (a := 2) (by decide) h64
  simp only [evalBOp, Nat.mod_eq_of_lt this]

theorem lsr_val (a n : Nat) (ha : a < W64) (h0 : n ≠ 0) (h64 : n < 64) :
    mulHi a (2 ^ (64 - n) % W64) = evalBOp (.lsr n) a 0 := by
  have h1 : 2 ^ (64 - n) < W64 := Nat.pow_lt_pow_right (a := 2) (by decide) (show 64 - n < 64 by omega)
  have hW : W64 = 2 ^ n * 2 ^ (64 - n) := by
    rw [← Nat.pow_add, show n + (64 - n) = 64 by omega]; rfl
  simp only [mulHi, evalBOp, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt ha]
  rw [hW, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]

theorem shl_big (a n : Nat) (h64 : 64 ≤ n) : evalBOp (.shl n) a 0 = 0 := by
  simp only [evalBOp, W64]
  rw [show n = 64 + (n - 64) by omega, Nat.pow_add, Nat.mul_comm (2 ^ 64), ← Nat.mul_assoc]
  exact Nat.mul_mod_left _ _

theorem lsr_big (a n : Nat) (h64 : 64 ≤ n) : evalBOp (.lsr n) a 0 = 0 := by
  simp only [evalBOp]
  apply Nat.div_eq_of_lt
  have : W64 ≤ 2 ^ n := by
    show 2 ^ 64 ≤ 2 ^ n
    exact Nat.pow_le_pow_right (by decide) h64
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) this

theorem wireR_lt {gs : Ws} {x a : Nat} (hx : WireR pin gs x a) : a < W64 := by
  rw [← hx.2]; exact evalW_lt pin gs x

theorem wprimG_spec {gs : Ws} {k : WConsts} (hk : WConstsR pin gs k) (op : BOp) (hop : op.WordOk)
    {x y a b : Nat} (hx : WireR pin gs x a) (hy : WireR pin gs y b) :
    WStep gs (wprimG k op x y gs).2 ∧ WireR pin (wprimG k op x y gs).2 (wprimG k op x y gs).1 (evalBOp op a b) ∧
      (wprimG k op x y gs).2.length ≤ gs.length + wprimCost op := by
  have ha := wireR_lt hx
  have hsub := wgate2_spec (pin := pin) WGate.sub .sub (fun _ _ _ => rfl) (fun _ _ _ h1 h2 => ⟨h1, h2⟩)
    (fun _ _ => by simp) hx hy
  cases op with
  | add =>
    obtain ⟨s, w⟩ := wgate2_spec (pin := pin) WGate.add .add (fun _ _ _ => rfl)
      (fun _ _ _ h1 h2 => ⟨h1, h2⟩) (fun _ _ => by simp) hx hy
    exact ⟨s, w, Nat.le_of_eq (wgate_length _ _)⟩
  | sub => exact ⟨hsub.1, hsub.2, Nat.le_of_eq (wgate_length _ _)⟩
  | ltu =>
    obtain ⟨s, w⟩ := wgate2_spec (pin := pin) WGate.ltu .ltu (fun _ _ _ => rfl)
      (fun _ _ _ h1 h2 => ⟨h1, h2⟩) (fun _ _ => by simp) hx hy
    exact ⟨s, w, Nat.le_of_eq (wgate_length _ _)⟩
  | notLower =>
    obtain ⟨s1, w1⟩ := wgate2_spec (pin := pin) WGate.ltu .ltu (fun _ _ _ => rfl)
      (fun _ _ _ h1 h2 => ⟨h1, h2⟩) (fun _ _ => by simp) hx hy
    obtain ⟨s2, w2⟩ := wmux_spec w1 (hk.1.mono s1) (hk.2.mono s1)
    exact ⟨s1.trans s2, w2.cast (notLower_of_ltu a b), by simp only [wprimG, wprimWith, wgate_length, wprimCost]; omega⟩
  | mul =>
    obtain ⟨s, w⟩ := wgate2_spec (pin := pin) WGate.mul .mul (fun _ _ _ => rfl)
      (fun _ _ _ h1 h2 => ⟨h1, h2⟩) (fun _ _ => by simp) hx hy
    exact ⟨s, w, Nat.le_of_eq (wgate_length _ _)⟩
  | div => exact False.elim hop
  | rem => exact False.elim hop
  | and =>
    obtain ⟨s, w⟩ := wgate2_spec (pin := pin) WGate.and .and (fun _ _ _ => rfl)
      (fun _ _ _ h1 h2 => ⟨h1, h2⟩) (fun _ _ => by simp) hx hy
    exact ⟨s, w, Nat.le_of_eq (wgate_length _ _)⟩
  | or =>
    obtain ⟨s, w⟩ := wgate2_spec (pin := pin) WGate.or .or (fun _ _ _ => rfl)
      (fun _ _ _ h1 h2 => ⟨h1, h2⟩) (fun _ _ => by simp) hx hy
    exact ⟨s, w, Nat.le_of_eq (wgate_length _ _)⟩
  | xor =>
    obtain ⟨s, w⟩ := wgate2_spec (pin := pin) WGate.xor .xor (fun _ _ _ => rfl)
      (fun _ _ _ h1 h2 => ⟨h1, h2⟩) (fun _ _ => by simp) hx hy
    exact ⟨s, w, Nat.le_of_eq (wgate_length _ _)⟩
  | eq =>
    obtain ⟨s1, w1⟩ := hsub
    obtain ⟨s2, w2⟩ := wmux_spec w1 (hk.1.mono s1) (hk.2.mono s1)
    exact ⟨s1.trans s2, w2.cast (eq_of_sub a b).1, by simp only [wprimG, wprimWith, wgate_length, wprimCost]; omega⟩
  | ne =>
    obtain ⟨s1, w1⟩ := hsub
    obtain ⟨s2, w2⟩ := wmux_spec w1 (hk.2.mono s1) (hk.1.mono s1)
    exact ⟨s1.trans s2, w2.cast (eq_of_sub a b).2, by simp only [wprimG, wprimWith, wgate_length, wprimCost]; omega⟩
  | shl n =>
    have hb : evalBOp (.shl n) a b = evalBOp (.shl n) a 0 := rfl
    rw [hb]
    by_cases h0 : n = 0
    · subst h0
      simp only [wprimG, wprimWith, ↓reduceIte]
      refine ⟨WStep.refl gs, hx.cast ?_, by simp [wprimCost]⟩
      simp only [evalBOp, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt ha]
    · by_cases h64 : 64 ≤ n
      · simp only [wprimG, wprimWith, h0, h64, ↓reduceIte]
        exact ⟨WStep.refl gs, hk.1.cast (shl_big a n h64).symm, by simp [wprimCost]⟩
      · simp only [wprimG, wprimWith, h0, h64, ↓reduceIte]
        have sc := wgate_step (g := .const (2 ^ n)) (gs := gs) trivial (by simp)
        have wc := (wgate_wireR pin (.const (2 ^ n)) gs)
        obtain ⟨s2, w2⟩ := wgate2_spec (pin := pin) WGate.mul .mul (fun _ _ _ => rfl)
          (fun _ _ _ h1 h2 => ⟨h1, h2⟩) (fun _ _ => by simp) (hx.mono sc) wc
        refine ⟨sc.trans s2, w2.cast (shl_val a n (by omega)), ?_⟩
        simp only [wgate_length, wprimCost]; omega
  | lsr n =>
    have hb : evalBOp (.lsr n) a b = evalBOp (.lsr n) a 0 := rfl
    rw [hb]
    by_cases h0 : n = 0
    · subst h0
      simp only [wprimG, wprimWith, ↓reduceIte]
      refine ⟨WStep.refl gs, hx.cast ?_, by simp [wprimCost]⟩
      simp only [evalBOp, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt ha]
    · by_cases h64 : 64 ≤ n
      · simp only [wprimG, wprimWith, h0, h64, ↓reduceIte]
        exact ⟨WStep.refl gs, hk.1.cast (lsr_big a n h64).symm, by simp [wprimCost]⟩
      · simp only [wprimG, wprimWith, h0, h64, ↓reduceIte]
        have sc := wgate_step (g := .const (2 ^ (64 - n))) (gs := gs) trivial (by simp)
        have wc := (wgate_wireR pin (.const (2 ^ (64 - n))) gs)
        have hm : ∀ (x y : Nat) (acc : List Nat), (WGate.mulh x y).val pin acc = mulHi (acc.getD x 0) (acc.getD y 0) :=
          fun _ _ _ => rfl
        have s2 := wgate_step (g := .mulh x (wgate (.const (2 ^ (64 - n))) gs).1)
          (gs := (wgate (.const (2 ^ (64 - n))) gs).2) ⟨(hx.mono sc).1, wc.1⟩ (by simp)
        have w2 := wgate_wireR pin (.mulh x (wgate (.const (2 ^ (64 - n))) gs).1) (wgate (.const (2 ^ (64 - n))) gs).2
        refine ⟨sc.trans s2, w2.cast ?_, ?_⟩
        · rw [hm]
          show mulHi (wv pin (wgate (.const (2 ^ (64 - n))) gs).2 x)
            (wv pin (wgate (.const (2 ^ (64 - n))) gs).2 (wgate (.const (2 ^ (64 - n))) gs).1) = _
          rw [(hx.mono sc).2, wc.2]
          exact lsr_val a n ha h0 (by omega)
        · simp only [wgate_length, wprimCost]; omega
  | asr n =>
    have hb : evalBOp (.asr n) a b = evalBOp (.asr n) a 0 := rfl
    rw [hb]
    by_cases h0 : n = 0
    · subst h0
      simp only [wprimG, wprimWith, ↓reduceIte]
      refine ⟨WStep.refl gs, hx.cast ?_, by simp [wprimCost]⟩
      simp only [evalBOp, Nat.pow_zero, Nat.div_one, Nat.sub_zero, Nat.mod_eq_of_lt ha]
      have hW : W64 - 2 ^ 64 = 0 := by decide
      split <;> simp [hW]
    · by_cases h64 : 64 ≤ n
      · simp only [wprimG, wprimWith, h0, h64, ↓reduceIte]
        let g1 := wgate (.const 9223372036854775808) gs
        let g2 := wgate (.ltu x g1.1) g1.2
        let g3 := wgate (.const 18446744073709551615) g2.2
        have s1 : WStep gs g1.2 := wgate_step (g := .const 9223372036854775808) (gs := gs) trivial (by simp)
        have w1 : WireR pin g1.2 g1.1 9223372036854775808 :=
          (wgate_wireR pin (.const 9223372036854775808) gs).cast (by decide : 9223372036854775808 % W64 = 9223372036854775808)
        obtain ⟨s2, w2⟩ := wgate2_spec (pin := pin) WGate.ltu .ltu (fun _ _ _ => rfl)
          (fun _ _ _ h1 h2 => ⟨h1, h2⟩) (fun _ _ => by simp) (hx.mono s1) w1
        have s12 : WStep gs g2.2 := s1.trans s2
        have s3 : WStep g2.2 g3.2 := wgate_step (g := .const 18446744073709551615) (gs := g2.2) trivial (by simp)
        have w3 : WireR pin g3.2 g3.1 (W64 - 1) :=
          (wgate_wireR pin (.const 18446744073709551615) g2.2).cast (by decide : 18446744073709551615 % W64 = W64 - 1)
        have s123 : WStep gs g3.2 := s12.trans s3
        obtain ⟨s4, w4⟩ := wmux_spec (w2.mono s3) (hk.1.mono s123) w3
        refine ⟨s123.trans s4, w4.cast ?_, ?_⟩
        · have hsub : 64 - n = 0 := by omega
          have hpow : W64 ≤ 2 ^ n := by rw [W64_eq]; exact Nat.pow_le_pow_right (by decide) h64
          have hdiv : a / 2 ^ n = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha hpow)
          simp only [evalBOp, Nat.mod_eq_of_lt ha, hsub, hdiv, Nat.pow_zero, Nat.zero_add]
          have hs : 9223372036854775808 % W64 = 9223372036854775808 := by decide
          rw [hs]
          by_cases hneg : a < 9223372036854775808 <;> simp [hneg]
        · simp only [wgate_length, wprimCost]; omega
      · simp only [wprimG, wprimWith, h0, h64, ↓reduceIte]
        let g1 := wgate (.const (2 ^ (64 - n))) gs
        let g2 := wgate (.mulh x g1.1) g1.2
        let g3 := wgate (.const 9223372036854775808) g2.2
        let g4 := wgate (.ltu x g3.1) g3.2
        let g5 := wgate (.const (W64 - 2 ^ (64 - n))) g4.2
        let g6 := wgate (.add g2.1 g5.1) g5.2
        have s1 : WStep gs g1.2 := wgate_step (g := .const (2 ^ (64 - n))) (gs := gs) trivial (by simp)
        have w1 := wgate_wireR pin (.const (2 ^ (64 - n))) gs
        have hm : ∀ (x y : Nat) (acc : List Nat), (WGate.mulh x y).val pin acc = mulHi (acc.getD x 0) (acc.getD y 0) :=
          fun _ _ _ => rfl
        have s2 : WStep g1.2 g2.2 := wgate_step (g := .mulh x g1.1) (gs := g1.2) ⟨(hx.mono s1).1, w1.1⟩ (by simp)
        have w2_raw := wgate_wireR pin (.mulh x g1.1) g1.2
        have w2 : WireR pin g2.2 g2.1 (a / 2 ^ n) := by
          refine w2_raw.cast ?_
          rw [hm]
          show mulHi (wv pin g1.2 x) (wv pin g1.2 g1.1) = a / 2 ^ n
          rw [(hx.mono s1).2, w1.2]
          have := lsr_val a n ha h0 (by omega)
          simpa [WGate.val, evalBOp, Nat.mod_eq_of_lt ha] using this
        have s12 : WStep gs g2.2 := s1.trans s2
        have s3 : WStep g2.2 g3.2 := wgate_step (g := .const 9223372036854775808) (gs := g2.2) trivial (by simp)
        have w3 : WireR pin g3.2 g3.1 9223372036854775808 :=
          (wgate_wireR pin (.const 9223372036854775808) g2.2).cast (by decide : 9223372036854775808 % W64 = 9223372036854775808)
        have s123 : WStep gs g3.2 := s12.trans s3
        obtain ⟨s4, w4⟩ := wgate2_spec (pin := pin) WGate.ltu .ltu (fun _ _ _ => rfl)
          (fun _ _ _ h1 h2 => ⟨h1, h2⟩) (fun _ _ => by simp) (hx.mono s123) w3
        have s1234 : WStep gs g4.2 := s123.trans s4
        have hmasklt : W64 - 2 ^ (64 - n) < W64 := by
          have hpos : 0 < 2 ^ (64 - n) := Nat.two_pow_pos _
          womega
        have s5 : WStep g4.2 g5.2 := wgate_step (g := .const (W64 - 2 ^ (64 - n))) (gs := g4.2) trivial (by simp)
        have w5 : WireR pin g5.2 g5.1 (W64 - 2 ^ (64 - n)) :=
          (wgate_wireR pin (.const (W64 - 2 ^ (64 - n))) g4.2).cast (Nat.mod_eq_of_lt hmasklt)
        have s12345 : WStep gs g5.2 := s1234.trans s5
        obtain ⟨s6, w6⟩ := wgate2_spec (pin := pin) WGate.add .add (fun _ _ _ => rfl)
          (fun _ _ _ h1 h2 => ⟨h1, h2⟩) (fun _ _ => by simp) (w2.mono (s3.trans (s4.trans s5))) w5
        have s123456 : WStep gs g6.2 := s12345.trans s6
        obtain ⟨s7, w7⟩ := wmux_spec (w4.mono (s5.trans s6)) (w2.mono (s3.trans (s4.trans (s5.trans s6)))) w6
        refine ⟨s123456.trans s7, w7.cast ?_, ?_⟩
        · simp only [evalBOp, Nat.mod_eq_of_lt ha]
          have hs : 9223372036854775808 % W64 = 9223372036854775808 := by decide
          rw [hs]
          by_cases hneg : a < 9223372036854775808
          · simp [hneg]
          · simp only [hneg, ↓reduceIte, ne_eq, not_true_eq_false]
            exact Nat.mod_eq_of_lt (asr_neg_lt a n ha)
        · simp only [wgate_length, wprimCost]; omega

/-- `if c ≠ 0 then t else e` on each of `m` word wires. -/
def muxW (c : Nat) : (m : Nat) → WWires m → WWires m → Ws → WWires m × Ws
  | 0, _, _, gs => (fun i => i.elim0, gs)
  | m + 1, t, e, gs =>
    let r := wgate (.mux c (t 0) (e 0)) gs
    let rs := muxW c m (fun i => t i.succ) (fun i => e i.succ) r.2
    (Fin.cases r.1 rs.1, rs.2)

theorem muxW_spec {c vc : Nat} : ∀ (m : Nat) (t e : WWires m) (T E : Fin m → Nat) (gs : Ws),
    WireR pin gs c vc → (∀ i, WireR pin gs (t i) (T i)) → (∀ i, WireR pin gs (e i) (E i)) →
    WStep gs (muxW c m t e gs).2 ∧
      (∀ j, WireR pin (muxW c m t e gs).2 ((muxW c m t e gs).1 j) (if vc ≠ 0 then T j else E j)) ∧
      (muxW c m t e gs).2.length ≤ gs.length + m
  | 0, _, _, _, _, gs, _, _, _ => ⟨WStep.refl gs, fun j => j.elim0, Nat.le_refl _⟩
  | m + 1, t, e, T, E, gs, hc, ht, he => by
    obtain ⟨s1, w1⟩ := wmux_spec hc (ht 0) (he 0)
    have l1 := wgate_length (.mux c (t 0) (e 0)) gs
    obtain ⟨s2, w2, l2⟩ := muxW_spec m (fun i => t i.succ) (fun i => e i.succ)
      (fun i => T i.succ) (fun i => E i.succ) _ (hc.mono s1) (fun i => (ht i.succ).mono s1)
      (fun i => (he i.succ).mono s1)
    refine ⟨s1.trans s2, fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) j
      · exact w1.mono s2
      · exact w2 i
    · simp only [muxW]; omega

/-- `n` copies of a builder in sequence. -/
def witerG {k : Nat} {σ : Type} (body : WWires k → σ → WWires k × σ) :
    Nat → WWires k → σ → WWires k × σ
  | 0, ws, gs => (ws, gs)
  | n + 1, ws, gs =>
    let r := body ws gs
    witerG body n r.1 r.2

/-- The word gates of a region, given the wires of its inputs. -/
def lowerRegionW (k : WConsts) : {a b : Nat} → Region a b → WWires a → Ws → WWires b × Ws
  | _, _, .prim op => fun ws gs =>
    let r := wprimG k op (ws ⟨0, by decide⟩) (ws ⟨1, by decide⟩) gs
    (fun _ => r.1, r.2)
  | _, _, .const c => fun _ gs =>
    let r := wgate (.const c) gs
    (fun _ => r.1, r.2)
  | _, _, .wire f => fun ws gs => (fun j => ws (f j), gs)
  | _, _, .seq f g => fun ws gs =>
    let r := lowerRegionW k f ws gs
    lowerRegionW k g r.1 r.2
  | _, _, .par f g => fun ws gs =>
    let r1 := lowerRegionW k f (fstVec ws) gs
    let r2 := lowerRegionW k g (sndVec ws) r1.2
    (appendVec r1.1 r2.1, r2.2)
  | _, _, .gamma (n := n) (m := m) t e => fun ws gs =>
    let rt := lowerRegionW k t (fun i => ws i.castSucc) gs
    let re := lowerRegionW k e (fun i => ws i.castSucc) rt.2
    muxW (ws (Fin.last n)) m rt.1 re.1 re.2
  | _, _, .theta n body => fun ws gs => witerG (lowerRegionW k body) n ws gs
  | _, _, .matVec _ _ _ => fun _ gs => (fun _ => 0, gs)
  | _, _, .hadamard _ => fun _ gs => (fun _ => 0, gs)
  | _, _, .lut _ => fun _ gs => (fun _ => 0, gs)
  | _, _, .optic _ _ => fun _ gs => (fun _ => 0, gs)

/-- The rows `lowerRegionW` appends. -/
def wCost : {a b : Nat} → Region a b → Nat
  | _, _, .prim op => wprimCost op
  | _, _, .const _ => 1
  | _, _, .wire _ => 0
  | _, _, .seq f g => wCost f + wCost g
  | _, _, .par f g => wCost f + wCost g
  | _, _, .gamma (m := m) t e => wCost t + wCost e + m
  | _, _, .theta n body => n * wCost body
  | _, _, .matVec _ _ _ => 0
  | _, _, .hadamard _ => 0
  | _, _, .lut _ => 0
  | _, _, .optic _ _ => 0

theorem witerG_spec {k : WConsts} {n : Nat} {body : WWires n → Ws → WWires n × Ws}
    {F : (Fin n → Nat) → (Fin n → Nat)} {C : Nat}
    (hbody : ∀ (ws : WWires n) (v : Fin n → Nat) (gs : Ws), WConstsR pin gs k → (∀ i, v i < W64) →
      (∀ i, WireR pin gs (ws i) (v i)) →
      WStep gs (body ws gs).2 ∧ (∀ j, WireR pin (body ws gs).2 ((body ws gs).1 j) (F v j)) ∧
        (∀ j, F v j < W64) ∧ (body ws gs).2.length ≤ gs.length + C) :
    ∀ (t : Nat) (ws : WWires n) (v : Fin n → Nat) (gs : Ws), WConstsR pin gs k → (∀ i, v i < W64) →
      (∀ i, WireR pin gs (ws i) (v i)) →
      WStep gs (witerG body t ws gs).2 ∧
        (∀ j, WireR pin (witerG body t ws gs).2 ((witerG body t ws gs).1 j) (iterate F t v j)) ∧
        (∀ j, iterate F t v j < W64) ∧ (witerG body t ws gs).2.length ≤ gs.length + t * C
  | 0, _, _, gs, _, hv, hw => ⟨WStep.refl gs, hw, hv, by simp [witerG]⟩
  | t + 1, ws, v, gs, hk, hv, hw => by
    obtain ⟨s1, w1, v1, l1⟩ := hbody ws v gs hk hv hw
    obtain ⟨s2, w2, v2, l2⟩ := witerG_spec hbody t _ _ _ (hk.mono s1) v1 w1
    refine ⟨s1.trans s2, w2, v2, ?_⟩
    simp only [witerG, Nat.succ_mul]; omega

/-- **The word lowering computes `Region.eval`.** -/
theorem lowerRegionW_spec {k : WConsts} : ∀ {a b : Nat} (r : Region a b), r.WordBackendOk →
    ∀ (ws : WWires a) (v : Fin a → Nat) (gs : Ws), WConstsR pin gs k → (∀ i, v i < W64) →
      (∀ i, WireR pin gs (ws i) (v i)) →
      WStep gs (lowerRegionW k r ws gs).2 ∧
        (∀ j, WireR pin (lowerRegionW k r ws gs).2 ((lowerRegionW k r ws gs).1 j) (r.eval v j)) ∧
        (∀ j, r.eval v j < W64) ∧ (lowerRegionW k r ws gs).2.length ≤ gs.length + wCost r
  | _, _, .prim op, hop, ws, v, gs, hk, hv, hw => by
    obtain ⟨s, w, l⟩ := wprimG_spec hk op hop (hw ⟨0, by decide⟩) (hw ⟨1, by decide⟩)
    exact ⟨s, fun _ => w, fun _ => evalBOp_lt _ _ _, l⟩
  | _, _, .const c, hc, _, _, gs, _, _, _ =>
    ⟨wgate_step trivial (by simp), fun _ => (wgate_wireR pin _ gs).cast (Nat.mod_eq_of_lt hc),
      fun _ => hc, Nat.le_of_eq (wgate_length _ _)⟩
  | _, _, .wire f, _, _, _, gs, _, hv, hw =>
    ⟨WStep.refl gs, fun j => hw (f j), fun j => hv (f j), Nat.le_refl _⟩
  | _, _, .seq f g, hr, ws, v, gs, hk, hv, hw => by
    obtain ⟨s1, w1, v1, l1⟩ := lowerRegionW_spec f hr.1 ws v gs hk hv hw
    obtain ⟨s2, w2, v2, l2⟩ := lowerRegionW_spec g hr.2 _ _ _ (hk.mono s1) v1 w1
    refine ⟨s1.trans s2, w2, v2, ?_⟩
    simp only [lowerRegionW, wCost]; omega
  | _, _, .par f g, hr, ws, v, gs, hk, hv, hw => by
    obtain ⟨s1, w1, v1, l1⟩ := lowerRegionW_spec f hr.1 (fstVec ws) (fstVec v) gs hk
      (fun i => hv _) (fun i => hw _)
    obtain ⟨s2, w2, v2, l2⟩ := lowerRegionW_spec g hr.2 (sndVec ws) (sndVec v) _ (hk.mono s1)
      (fun i => hv _) (fun i => (hw _).mono s1)
    refine ⟨s1.trans s2, fun j => ?_, fun j => ?_, ?_⟩
    · simp only [lowerRegionW, Region.eval, appendVec]
      split
      · exact (w1 _).mono s2
      · exact w2 _
    · simp only [Region.eval, appendVec]
      split
      · exact v1 _
      · exact v2 _
    · simp only [lowerRegionW, wCost]; omega
  | _, _, .gamma (n := n) (m := m) t e, hr, ws, v, gs, hk, hv, hw => by
    obtain ⟨s1, w1, v1, l1⟩ := lowerRegionW_spec t hr.1 (fun i => ws i.castSucc)
      (fun i => v i.castSucc) gs hk (fun i => hv _) (fun i => hw _)
    obtain ⟨s2, w2, v2, l2⟩ := lowerRegionW_spec e hr.2 (fun i => ws i.castSucc)
      (fun i => v i.castSucc) _ (hk.mono s1) (fun i => hv _) (fun i => (hw _).mono s1)
    obtain ⟨s3, w3, l3⟩ := muxW_spec m _ _ _ _ _ (((hw (Fin.last n)).mono s1).mono s2)
      (fun i => (w1 i).mono s2) w2
    refine ⟨s1.trans (s2.trans s3), fun j => (w3 j).cast (by simp only [Region.eval]; split <;> rfl),
      fun j => ?_, ?_⟩
    · simp only [Region.eval]
      split
      · exact v1 j
      · exact v2 j
    · simp only [lowerRegionW, wCost]; omega
  | _, _, .theta n body, hr, ws, v, gs, hk, hv, hw =>
    witerG_spec (fun ws v gs hk hv hw => lowerRegionW_spec body hr ws v gs hk hv hw) n ws v gs hk hv hw

/-! ## The circuit of a region -/

/-- One public copy row `w + 0` per output wire. -/
def copyOutW (zw : Nat) : (b : Nat) → WWires b → Ws → Ws
  | 0, _, gs => gs
  | b + 1, ws, gs => copyOutW zw b (fun i => ws i.succ) (wgate (.add (ws 0) zw) gs).2

theorem copyOutW_spec {zw : Nat} : ∀ (b : Nat) (ws : WWires b) (V : Fin b → Nat) (gs : Ws),
    WireR pin gs zw 0 → (∀ j, WireR pin gs (ws j) (V j)) → (∀ j, V j < W64) →
    WStep gs (copyOutW zw b ws gs) ∧ (copyOutW zw b ws gs).length = gs.length + b ∧
      ∀ j : Fin b, WireR pin (copyOutW zw b ws gs) (gs.length + j.val) (V j)
  | 0, _, _, gs, _, _, _ => ⟨WStep.refl gs, rfl, fun j => j.elim0⟩
  | b + 1, ws, V, gs, hz, hw, hV => by
    obtain ⟨s1, w1⟩ := wgate2_spec (pin := pin) WGate.add .add (fun _ _ _ => rfl)
      (fun _ _ _ h1 h2 => ⟨h1, h2⟩) (fun _ _ => by simp) (hw 0) hz
    have e : evalBOp .add (V 0) 0 = V 0 := by
      have := hV 0
      simp only [evalBOp, W64] at this ⊢
      omega
    have l1 := wgate_length (.add (ws 0) zw) gs
    obtain ⟨s2, l2, w2⟩ := copyOutW_spec b (fun i => ws i.succ) (fun i => V i.succ) _ (hz.mono s1)
      (fun j => (hw j.succ).mono s1) (fun j => hV _)
    refine ⟨s1.trans s2, by simp only [copyOutW, l2, l1]; omega, fun j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · exact (w1.cast e).mono s2
    · have := w2 i
      rw [l1] at this
      simpa [copyOutW, Nat.add_assoc, Nat.add_comm 1] using this

end

/-- `a` input rows, the constants `0` and `1`, the rows of the region, and one public copy row
per output word. -/
def regionGatesW {a b : Nat} (r : Region a b) : Ws :=
  let z := wgate (.const 0) (List.replicate a WGate.inp)
  let o := wgate (.const 1) z.2
  let res := lowerRegionW ⟨z.1, o.1⟩ r (fun i => i.val) o.2
  copyOutW z.1 b res.1 res.2

/-! ## Executable lowering

Only the array accumulator passes from one builder to the next. Consecutive mux
outputs are an interval of wire numbers, so looking one up takes no traversal of
the preceding outputs. The primitive gate sequences are shared with the specification. -/

private theorem wprimWith_array (k : WConsts) (op : BOp) (x y : Nat) (gs : Array WGate) :
    wprimG k op x y gs.toList =
      ((wprimWith wgateA k op x y gs).1, (wprimWith wgateA k op x y gs).2.toList) := by
  cases op <;> simp only [wprimG, wprimWith, wgateA_spec] <;>
    split <;> (try split) <;> rfl

private def muxWA (c m : Nat) (t e : WWires m) (gs : Array WGate) : WWires m × Array WGate :=
  let start := gs.size
  (fun i => start + i.val, gs ++ Array.ofFn fun i => WGate.mux c (t i) (e i))

private theorem muxW_interval (c : Nat) : ∀ (m : Nat) (t e : WWires m) (gs : Ws),
    muxW c m t e gs =
      (fun i => gs.length + i.val, gs ++ List.ofFn fun i => WGate.mux c (t i) (e i))
  | 0, _, _, gs => by
    apply Prod.ext
    · funext i; exact i.elim0
    · simp [muxW]
  | m + 1, t, e, gs => by
    simp only [muxW, muxW_interval c m]
    apply Prod.ext
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [wgate]
      · simp [wgate, Nat.add_assoc, Nat.add_comm 1]
    · simp [wgate, List.ofFn_succ, List.append_assoc]

private theorem muxWA_spec (c m : Nat) (t e : WWires m) (gs : Array WGate) :
    muxW c m t e gs.toList = ((muxWA c m t e gs).1, (muxWA c m t e gs).2.toList) := by
  simp [muxW_interval, muxWA]

private theorem witerG_array {k : Nat} (f : WWires k → Ws → WWires k × Ws)
    (g : WWires k → Array WGate → WWires k × Array WGate)
    (h : ∀ ws (gs : Array WGate), f ws gs.toList = ((g ws gs).1, (g ws gs).2.toList)) :
    ∀ (n : Nat) (ws : WWires k) (gs : Array WGate), witerG f n ws gs.toList =
      ((witerG g n ws gs).1, (witerG g n ws gs).2.toList)
  | 0, _, _ => rfl
  | n + 1, ws, gs => by
    simp only [witerG, h, witerG_array f g h n]

private def lowerRegionWA (k : WConsts) : {a b : Nat} → Region a b → WWires a → Array WGate → WWires b × Array WGate
  | _, _, .prim op => fun ws gs =>
    let r := wprimWith wgateA k op (ws ⟨0, by decide⟩) (ws ⟨1, by decide⟩) gs
    let w := r.1
    (fun _ => w, r.2)
  | _, _, .const c => fun _ gs =>
    let r := wgateA (.const c) gs
    let w := r.1
    (fun _ => w, r.2)
  | _, _, .wire f => fun ws gs => (fun j => ws (f j), gs)
  | _, _, .seq f g => fun ws gs =>
    let r := lowerRegionWA k f ws gs
    lowerRegionWA k g r.1 r.2
  | _, _, .par f g => fun ws gs =>
    let r1 := lowerRegionWA k f (fstVec ws) gs
    let r2 := lowerRegionWA k g (sndVec ws) r1.2
    (appendVec r1.1 r2.1, r2.2)
  | _, _, .gamma (n := n) (m := m) t e => fun ws gs =>
    let rt := lowerRegionWA k t (fun i => ws i.castSucc) gs
    let re := lowerRegionWA k e (fun i => ws i.castSucc) rt.2
    muxWA (ws (Fin.last n)) m rt.1 re.1 re.2
  | _, _, .theta n body => fun ws gs => witerG (lowerRegionWA k body) n ws gs
  | _, _, .matVec _ _ _ => fun _ gs => (fun _ => 0, gs)
  | _, _, .hadamard _ => fun _ gs => (fun _ => 0, gs)
  | _, _, .lut _ => fun _ gs => (fun _ => 0, gs)
  | _, _, .optic _ _ => fun _ gs => (fun _ => 0, gs)

private theorem lowerRegionWA_spec (k : WConsts) :
    ∀ {a b : Nat} (r : Region a b) (ws : WWires a) (gs : Array WGate),
      lowerRegionW k r ws gs.toList =
        ((lowerRegionWA k r ws gs).1, (lowerRegionWA k r ws gs).2.toList)
  | _, _, .prim op, _, _ => by simp only [lowerRegionW, lowerRegionWA, wprimWith_array]
  | _, _, .const c, _, _ => by simp only [lowerRegionW, lowerRegionWA, wgateA_spec]
  | _, _, .wire _, _, _ => rfl
  | _, _, .seq f g, _, _ => by
    simp only [lowerRegionW, lowerRegionWA, lowerRegionWA_spec k f, lowerRegionWA_spec k g]
  | _, _, .par f g, _, _ => by
    simp only [lowerRegionW, lowerRegionWA, lowerRegionWA_spec k f, lowerRegionWA_spec k g]
  | _, _, .gamma t e, _, _ => by
    simp only [lowerRegionW, lowerRegionWA, lowerRegionWA_spec k t, lowerRegionWA_spec k e, muxWA_spec]
  | _, _, .theta n body, ws, gs =>
    witerG_array (lowerRegionW k body) (lowerRegionWA k body) (lowerRegionWA_spec k body) n ws gs
  | _, _, .matVec _ _ _, _, _ => rfl
  | _, _, .hadamard _, _, _ => rfl
  | _, _, .lut _, _, _ => rfl
  | _, _, .optic _ _, _, _ => rfl

private theorem copyOutW_interval (z : Nat) : ∀ (b : Nat) (ws : WWires b) (gs : Ws),
    copyOutW z b ws gs = gs ++ List.ofFn fun i => WGate.add (ws i) z
  | 0, _, _ => by simp [copyOutW]
  | b + 1, ws, gs => by
    rw [copyOutW, copyOutW_interval z b]
    simp [List.ofFn_succ, wgate, List.append_assoc]

def regionGatesWFast {a b : Nat} (r : Region a b) : Array WGate :=
  let z := wgateA (.const 0) (Array.replicate a WGate.inp)
  let o := wgateA (.const 1) z.2
  let res := lowerRegionWA ⟨z.1, o.1⟩ r (fun i => i.val) o.2
  res.2 ++ Array.ofFn fun i => WGate.add (res.1 i) z.1

theorem regionGatesWFast_eq {a b : Nat} (r : Region a b) :
    (regionGatesWFast r).toList = regionGatesW r := by
  unfold regionGatesW regionGatesWFast
  rw [← Array.toList_replicate]
  simp only [wgateA_spec, lowerRegionWA_spec, copyOutW_interval, Array.toList_append, Array.toList_ofFn]

private def regionGatesWList {a b : Nat} (r : Region a b) := (regionGatesWFast r).toList

@[csimp] theorem regionGatesW_eq_list : @regionGatesW = @regionGatesWList := by
  funext a b r
  exact (regionGatesWFast_eq r).symm

#assert_std_axioms regionGatesWFast_eq
#assert_std_axioms regionGatesW_eq_list

def regionCircuitW {a b : Nat} (r : Region a b) : WCircuit :=
  { gates := regionGatesW r, nOut := b }

/-- The word-level descriptor of a region. -/
def compileRegionW {a b : Nat} (r : Region a b) : CanonicalDescriptor :=
  wDescriptor (regionCircuitW r)

/-- A structural bound on the number of rows of table `w`. -/
def regionCostW {a b : Nat} (r : Region a b) : Nat := a + 2 + wCost r + b

/-- Word `w` of a vector, `0` past its end. -/
def regionPinW {n : Nat} (v : Fin n → Nat) : Nat → Nat := fun w =>
  if h : w < n then v ⟨w, h⟩ else 0

/-- The public word of each row: `ins` on the first `a` rows, `outs` on the last `b` gate rows. -/
def regionWordW {a b : Nat} (r : Region a b) (ins : Fin a → Nat) (outs : Fin b → Nat) (row : Nat) : Nat :=
  if row < a then regionPinW ins row
  else if (regionGatesW r).length - b ≤ row then regionPinW outs (row - ((regionGatesW r).length - b))
  else 0

/-- The public columns, one entry per row: the low and high halves of the public words. -/
def publicColumnsW {a b : Nat} (r : Region a b) (ins : Fin a → Nat) (outs : Fin b → Nat) :
    List (String × List Nat) :=
  let gs := regionGatesW r
  let outputStart := gs.length - b
  let rows := List.range (wRows ⟨gs, b⟩)
  let word := fun row =>
    if row < a then regionPinW ins row
    else if outputStart ≤ row then regionPinW outs (row - outputStart)
    else 0
  [("plo", rows.map fun row => word row % 4294967296),
   ("phi", rows.map fun row => word row / 4294967296 % 4294967296)]

/-- Public columns: halves of `ins` on the input rows, halves of `outs` on the output rows. -/
def regionStatementW {a b : Nat} (r : Region a b) (ins : Fin a → Nat) (outs : Fin b → Nat) :
    TableAssignment := fun _ col row =>
  match (publicColumnsW r ins outs).lookup col with
  | some l => Fp61.ofNat (l.getD row 0)
  | none => Fp61.ofNat 0

/-- The committed columns of the honest witness, as `(table, column, values)`. -/
def regionWitnessColumnsW {a b : Nat} (r : Region a b) (ins : Fin a → Nat) :
    List (String × String × List Nat) :=
  wWitnessColumns (regionCircuitW r) (regionPinW ins)

/-- The honest witness: the entries of `regionWitnessColumnsW`. -/
def regionWitnessW {a b : Nat} (r : Region a b) (ins : Fin a → Nat) : TableAssignment :=
  witnessOfW (regionCircuitW r) (regionPinW ins)

theorem regionPinW_lt {n : Nat} (v : Fin n → Nat) (hv : ∀ i, v i < W64) (w : Nat) : regionPinW v w < W64 := by
  unfold regionPinW
  split
  · exact hv _
  · decide

theorem replicate_winp_wf (n : Nat) : WGatesWF (List.replicate n WGate.inp) := by
  intro r h
  simp [WGate.WFAt]

theorem replicate_winp_wireR (pin : Nat → Nat) (n w : Nat) (hw : w < n) :
    WireR pin (List.replicate n WGate.inp) w (pin w % W64) := by
  have hl : w < (List.replicate n WGate.inp).length := by simpa using hw
  refine ⟨hl, ?_⟩
  unfold wv
  rw [evalW_getD pin _ w hl]
  simp only [List.getElem_replicate, WGate.val, List.length_take, evalW_length, List.length_replicate]
  rw [Nat.min_eq_left (Nat.le_of_lt hw)]

/-- The row list of a region the word backend lowers: its shape, its size, and the values of
its input and output rows on the inputs `ins`. -/
theorem regionGatesW_facts {a b : Nat} (r : Region a b) (hr : r.WordBackendOk) (ins : Fin a → Nat)
    (hin : ∀ i, ins i < W64) :
    (∃ e, regionGatesW r = List.replicate a WGate.inp ++ e ∧ ∀ g ∈ e, g ≠ WGate.inp) ∧
    WGatesWF (regionGatesW r) ∧
    (regionGatesW r).length ≤ regionCostW r ∧
    a + 2 + b ≤ (regionGatesW r).length ∧
    (∀ w, w < a → wv (regionPinW ins) (regionGatesW r) w = regionPinW ins w) ∧
    (∀ d, d < b → wv (regionPinW ins) (regionGatesW r) ((regionGatesW r).length - b + d) =
      regionPinW (r.eval ins) d) ∧
    ∀ j, r.eval ins j < W64 := by
  have hInp : ∀ w, w < a → WireR (regionPinW ins) (List.replicate a WGate.inp) w (regionPinW ins w) :=
    fun w hw => (replicate_winp_wireR (regionPinW ins) a w hw).cast
      (Nat.mod_eq_of_lt (regionPinW_lt ins hin w))
  have sz : WStep (List.replicate a WGate.inp) (wgate (.const 0) (List.replicate a WGate.inp)).2 :=
    wgate_step trivial (by simp)
  have bz : WireR (regionPinW ins) (wgate (.const 0) (List.replicate a WGate.inp)).2
      (wgate (.const 0) (List.replicate a WGate.inp)).1 0 :=
    (wgate_wireR _ _ _).cast (by decide : (0 : Nat) % W64 = 0)
  have so : WStep (wgate (.const 0) (List.replicate a WGate.inp)).2
      (wgate (.const 1) (wgate (.const 0) (List.replicate a WGate.inp)).2).2 := wgate_step trivial (by simp)
  have bo : WireR (regionPinW ins) (wgate (.const 1) (wgate (.const 0) (List.replicate a WGate.inp)).2).2
      (wgate (.const 1) (wgate (.const 0) (List.replicate a WGate.inp)).2).1 1 :=
    (wgate_wireR _ _ _).cast (by decide : (1 : Nat) % W64 = 1)
  have lz := wgate_length (.const 0) (List.replicate a WGate.inp)
  have lo := wgate_length (.const 1) (wgate (.const 0) (List.replicate a WGate.inp)).2
  have s0 := sz.trans so
  have hk : WConstsR (regionPinW ins) (wgate (.const 1) (wgate (.const 0) (List.replicate a WGate.inp)).2).2
      ⟨(wgate (.const 0) (List.replicate a WGate.inp)).1,
        (wgate (.const 1) (wgate (.const 0) (List.replicate a WGate.inp)).2).1⟩ := ⟨bz.mono so, bo⟩
  obtain ⟨s1, w1, v1, l1⟩ := lowerRegionW_spec r hr (fun i => i.val) ins _ hk hin
    (fun i => ((hInp i.val i.isLt).cast (by simp [regionPinW])).mono s0)
  obtain ⟨s2, l2, b2⟩ := copyOutW_spec (pin := regionPinW ins) b _ _ _ ((bz.mono so).mono s1) w1 v1
  have sAll := s0.trans (s1.trans s2)
  have hlen := WStep.length_le s1
  rw [lo, lz, List.length_replicate] at l1 hlen
  have hfin : regionGatesW r = copyOutW _ b _ _ := rfl
  rw [← hfin] at l2 b2 sAll
  generalize List.length (lowerRegionW _ r _ _).2 = L at l1 hlen l2 b2
  refine ⟨sAll.ext, sAll.wf (replicate_winp_wf _), by unfold regionCostW; omega, by omega,
    fun w hw => ((hInp w hw).mono sAll).2, fun d hd => ?_, v1⟩
  have := (b2 ⟨d, hd⟩).2
  rw [show (regionGatesW r).length - b + d = L + d by omega, this]
  simp [regionPinW, hd]

/-- The circuit of a lowered region within the row bound is well formed and fits the table. -/
theorem regionCircuitW_wf_fit {a b : Nat} (r : Region a b) (hr : r.WordBackendOk)
    (hfit : regionCostW r ≤ 2 ^ 24) :
    WGatesWF (regionCircuitW r).gates ∧ (regionCircuitW r).gates.length ≤ 2 ^ 24 := by
  obtain ⟨_, hwf, hcost, _⟩ := regionGatesW_facts r hr (fun _ => 0) (fun _ => by decide)
  exact ⟨hwf, Nat.le_trans hcost hfit⟩

/-- The word descriptor of a lowered region within the row bound passes the schema validator. -/
theorem compileRegionW_valid {a b : Nat} (r : Region a b) (hr : r.WordBackendOk)
    (hfit : regionCostW r ≤ 2 ^ 24) : validateDescriptor (compileRegionW r) = .ok () := by
  obtain ⟨h1, h2⟩ := regionCircuitW_wf_fit r hr hfit
  exact wDescriptor_valid (regionCircuitW r) h1 h2

/-! ## The statement on input and output rows -/

theorem statementW_get {a b : Nat} (r : Region a b) (ins : Fin a → Nat) (outs : Fin b → Nat)
    (row : Nat) (hrow : row < wRows (regionCircuitW r)) :
    regionStatementW r ins outs "w" "plo" row = Fp61.ofNat (regionWordW r ins outs row % 4294967296) ∧
      regionStatementW r ins outs "w" "phi" row =
        Fp61.ofNat (regionWordW r ins outs row / 4294967296 % 4294967296) := by
  have h1 : regionStatementW r ins outs "w" "plo" row = Fp61.ofNat (((List.range (wRows (regionCircuitW r))).map
      fun row => regionWordW r ins outs row % 4294967296).getD row 0) := rfl
  have h2 : regionStatementW r ins outs "w" "phi" row = Fp61.ofNat (((List.range (wRows (regionCircuitW r))).map
      fun row => regionWordW r ins outs row / 4294967296 % 4294967296).getD row 0) := rfl
  rw [h1, h2]
  simp [List.getD_eq_getElem?_getD, hrow]

theorem winp_row_lt {a : Nat} {gs e : Ws} (hgs : gs = List.replicate a WGate.inp ++ e)
    (he : ∀ g ∈ e, g ≠ WGate.inp) {row : Nat} (h : gs[row]? = some WGate.inp) : row < a := by
  apply Classical.byContradiction
  intro hn
  rw [hgs, List.getElem?_append_right (by simpa using Nat.le_of_not_lt hn)] at h
  exact he _ (List.mem_of_getElem? h) rfl

theorem wIsPub_out (c : WCircuit) (row : Nat) (h1 : row < c.gates.length)
    (h2 : c.gates.length - c.nOut ≤ row) : c.isPub row = true := by
  simp [WCircuit.isPub, h1, h2]

theorem wIsPub_cases (c : WCircuit) (row : Nat) (h : c.isPub row = true) :
    row < c.gates.length ∧ (c.gates[row]? = some WGate.inp ∨ c.gates.length - c.nOut ≤ row) := by
  simpa [WCircuit.isPub] using h

theorem halves_inj {x y : Nat} (hx : x < 18446744073709551616) (hy : y < 18446744073709551616)
    (h1 : Fp61.ofNat (x % 4294967296) = Fp61.ofNat (y % 4294967296))
    (h2 : Fp61.ofNat (x / 4294967296 % 4294967296) = Fp61.ofNat (y / 4294967296)) : x = y := by
  have hp : (4294967296 : Nat) < p61 := by decide
  have e1 := fp61_ofNat_inj_lt (by omega) (by omega) h1
  have e2 := fp61_ofNat_inj_lt (by omega) (by omega) h2
  omega

/-- **Soundness.** On a region the word backend lowers, within the row bound, a satisfying
assignment for the statement of the words `ins` and `outs` forces `outs` to be the region's
value on `ins`. -/
theorem compileRegionW_sound {a b : Nat} (r : Region a b) (hr : r.WordBackendOk)
    (hfit : regionCostW r ≤ 2 ^ 24) (ins : Fin a → Nat) (hin : ∀ i, ins i < W64)
    (outs : Fin b → Nat) (hout : ∀ j, outs j < W64) (wit : TableAssignment)
    (hsat : Sat (compileRegionW r) (regionStatementW r ins outs) wit) : outs = r.eval ins := by
  obtain ⟨⟨e, hgs, he⟩, hwf, hcost, hlen, _, hOut, hlt⟩ := regionGatesW_facts r hr ins hin
  have hN : (regionGatesW r).length ≤ wRows (regionCircuitW r) := length_le_wRows (regionCircuitW r)
  have hpub := wDescriptor_sound (regionCircuitW r) (regionStatementW r ins outs) wit hwf
    (Nat.le_trans hcost hfit) (regionPinW ins) (fun row hrow => by
      have h1 := winp_row_lt hgs he hrow
      have hp := regionPinW_lt ins hin row
      obtain ⟨p1, p2⟩ := statementW_get r ins outs row (by omega)
      simp only [regionWordW, h1, ↓reduceIte] at p1 p2
      rw [p1, p2]
      simp only [W64, W32] at hp ⊢
      exact ⟨congrArg Fp61.ofNat (by omega), congrArg Fp61.ofNat (by omega)⟩) hsat
  funext j
  have hj := j.isLt
  have hrow : (regionGatesW r).length - b + j.val < (regionGatesW r).length := by omega
  obtain ⟨q1, q2⟩ := hpub ((regionGatesW r).length - b + j.val)
    (wIsPub_out (regionCircuitW r) _ hrow (by show (regionGatesW r).length - b ≤ _; omega))
  obtain ⟨p1, p2⟩ := statementW_get r ins outs ((regionGatesW r).length - b + j.val) (by omega)
  have hv : ((regionCircuitW r).eval (regionPinW ins)).getD ((regionGatesW r).length - b + j.val) 0 =
      r.eval ins j := by
    have := hOut j.val hj
    simp only [regionPinW, hj, ↓reduceDIte] at this
    exact this
  have hw : regionWordW r ins outs ((regionGatesW r).length - b + j.val) = outs j := by
    simp only [regionWordW]
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show (regionGatesW r).length - b + j.val - ((regionGatesW r).length - b) = j.val by omega]
    simp [regionPinW, hj]
  rw [hv] at q1 q2
  rw [hw, q1] at p1
  rw [hw, q2] at p2
  have h1 := hout j
  have h2 := hlt j
  simp only [W64, W32] at h1 h2 p1 p2
  exact halves_inj h1 h2 p1.symm p2.symm

/-- **Completeness.** On a region the word backend lowers, within the row bound, the honest
witness satisfies the statement of the words `ins` and the region's value on them. -/
theorem compileRegionW_complete {a b : Nat} (r : Region a b) (hr : r.WordBackendOk)
    (hfit : regionCostW r ≤ 2 ^ 24) (ins : Fin a → Nat) (hin : ∀ i, ins i < W64) :
    Sat (compileRegionW r) (regionStatementW r ins (r.eval ins)) (regionWitnessW r ins) := by
  obtain ⟨⟨e, hgs, he⟩, hwf, hcost, hlen, hIn, hOut, _⟩ := regionGatesW_facts r hr ins hin
  have hN : (regionGatesW r).length ≤ wRows (regionCircuitW r) := length_le_wRows (regionCircuitW r)
  refine wDescriptor_complete (regionCircuitW r) (regionPinW ins) _ hwf (Nat.le_trans hcost hfit) ?_
  intro row hp
  have hp' : row < (regionGatesW r).length ∧
      ((regionGatesW r)[row]? = some WGate.inp ∨ (regionGatesW r).length - b ≤ row) :=
    wIsPub_cases (regionCircuitW r) row hp
  obtain ⟨hrow, hp'⟩ := hp'
  obtain ⟨p1, p2⟩ := statementW_get r ins (r.eval ins) row (by omega)
  have hb := evalW_lt (regionPinW ins) (regionGatesW r) row
  have hword : regionWordW r ins (r.eval ins) row =
      ((regionCircuitW r).eval (regionPinW ins)).getD row 0 := by
    simp only [regionWordW]
    by_cases h1 : row < a
    · rw [ite_eq_left h1]; exact (hIn row h1).symm
    · have h2 : (regionGatesW r).length - b ≤ row := by
        rcases hp' with hp' | hp'
        · exact absurd (winp_row_lt hgs he hp') h1
        · exact hp'
      rw [ite_eq_right h1, ite_eq_left h2]
      have := hOut (row - ((regionGatesW r).length - b)) (by omega)
      rw [show (regionGatesW r).length - b + (row - ((regionGatesW r).length - b)) = row by omega] at this
      exact this.symm
  rw [hword] at p1 p2
  rw [p1, p2]
  exact ⟨rfl, congrArg Fp61.ofNat (by
    have : ((regionCircuitW r).eval (regionPinW ins)).getD row 0 < 18446744073709551616 := hb
    simp only [W32]
    omega)⟩

/-- Emit a descriptor only when both the source counters and the backend fit. -/
def compilePanW? {k : Nat} (st : PureStmt k) : Option CanonicalDescriptor :=
  let r := lowerPanToRegion st
  if r.wordBackendOkB && decide (st.maxReps < W64) && decide (regionCostW r ≤ 2 ^ 24)
  then some (compileRegionW r) else none

/-- A checked descriptor has an honest witness for an actual source execution. Every
satisfying word output agrees with that execution, including through counted loops. -/
theorem compilePanW_spec {k : Nat} (st : PureStmt k) {desc : CanonicalDescriptor}
    (hc : compilePanW? st = some desc) (d : Nat) (s : State) (hin : ∀ i, restrict k s i < W64) :
    let r := lowerPanToRegion st
    ∃ s', Runs (st.toP d) s s' ∧ (∀ i, restrict k s' i < W64) ∧
      (∀ v, k ≤ v → v < k + d → s'.vars v = s.vars v) ∧
      Sat desc (regionStatementW r (restrict k s) (restrict k s')) (regionWitnessW r (restrict k s)) ∧
      ∀ outs, (∀ j, outs j < W64) → ∀ wit, Sat desc (regionStatementW r (restrict k s) outs) wit →
        outs = restrict k s' := by
  simp only [compilePanW?, Bool.and_eq_true, decide_eq_true_eq] at hc
  split at hc
  case isFalse => cases hc
  rename_i h
  obtain ⟨⟨hw, hm⟩, cost⟩ := h
  cases Option.some.inj hc
  have ok := (Region.wordBackendOkB_iff _).mp hw
  have wf := lowerPan_wf st (lowerPan_constsOk st ok) (st.repsOk_of_max hm)
  obtain ⟨s', run, eq, frame⟩ := lowerPanToRegion_sound st d s (st.repsOk_of_max hm)
  refine ⟨s', run, ?_, frame, ?_, ?_⟩
  · rw [eq]
    exact Region.eval_lt _ wf _ hin
  · rw [eq]
    exact compileRegionW_complete _ ok cost _ hin
  · intro outs hout wit sat
    rw [eq]
    exact compileRegionW_sound _ ok cost _ hin outs hout wit sat

#assert_std_axioms compilePanW_spec

/-! ## Falsifiers -/

/-- No witness satisfies the word descriptor of `2 + 3` for the claimed output `6`. -/
theorem falsifier_word_wrong_sum_rejected :
    ∀ wit : TableAssignment,
      ¬ Sat (compileRegionW addRegion) (regionStatementW addRegion addIns fun _ => 6) wit := by
  intro wit hsat
  have h := congrFun (compileRegionW_sound addRegion trivial (by decide) addIns addIns_lt (fun _ => 6)
    (fun _ => (by decide : (6 : Nat) < W64)) wit hsat) ⟨0, by decide⟩
  have h5 : addRegion.eval addIns ⟨0, by decide⟩ = 5 := rfl
  exact absurd (show (6 : Nat) = 5 from h.trans h5) (by decide)

/-- A constant that is not a word is outside `WordBackendOk`. -/
theorem falsifier_word_backend_excludes_nonword_const : ¬ (Region.const W64).WordBackendOk :=
  fun h => Nat.lt_irrefl _ h

end Dsig.Compiler.RegionDescriptor
