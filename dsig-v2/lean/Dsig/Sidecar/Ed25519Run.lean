import Dsig.Sidecar.Run
import Dsig.Sidecar.Ed25519

/-!
# `Dsig.Sidecar.Ed25519Run` — the Ed25519 sidecar's input vector from a signature's public bits

`order` computes every slot of `Ed25519.circuit`'s input (layout in `Dsig.Sidecar.Ed25519`) from
slot `0` and the 1,024 public bits of `A_enc`, `R_enc`, `k` and `S` (slots `1 .. 1024`):

1. `y_A`, `y_R` from their 255 bits (the `pack` gadgets);
2. `x_A`, `x_R` by RFC 8032's square root (`Run.Hint.edX`), with the parity of the sign bit;
3. the bits of `x_A`, `x_R` (`Run.Hint.bits`; bit `0` is the sign bit again);
4. `-A` and `B - A` (`negA`, `subB`), `Q_0 = O` (`q0`), then `Q_{c + 1}` from `Q_c`, `c < 128`
   (`seg c`), each by running the gadget's program;
5. `X([8] A)`, `X([8] R)` (`eight`) and their inverses (`Run.Hint.inv`).

`run_eq`: for **every** input on which the circuit holds, running `order` from any vector that
agrees with it on slots `0 .. 1024` gives it on every slot below `inSize`. The uniqueness of the
square root is `edX_eq`: on the curve, a `y` and the parity of `x` fix `x` (over `GF(p)`, `p` prime,
`p ≡ 5 (mod 8)`, `sqrtM1 ^ 2 = -1`, `d + 1 ≠ 0`).

`artifact` is the `QRN1` encoding (`Run.encode`) the prover runs per signature
(`dsig-sidecar/src/run.rs`), written by `lake exe sidecar-emit` as `ed25519.qrun`.
-/

namespace Dsig.Sidecar.Ed25519Run

open Dsig.Curves Dsig.Curves.Fp25519 Dsig.Curves.FieldProg Dsig.Curves.Edwards Dsig.Curves.Verify
open Dsig.Sidecar.Run Dsig.Sidecar.Ed25519

set_option autoImplicit false
set_option exponentiation.threshold 2048

/-! ## The square root -/

/-- A square root of `-1` modulo `p`: `2 ^ ((p - 1) / 4)`. -/
def sqrtM1 : Nat := 19681161376707505956807079304988542015446066515923890162744021073123829784752

theorem sqrtM1_sq : (Fin.ofNat p sqrtM1 : F) * Fin.ofNat p sqrtM1 = -1 := by decide

theorem d_add_one : (Fin.ofNat p dNat : F) + 1 ≠ 0 := by decide

theorem two_ne_zero : (2 : F) ≠ 0 := by decide

theorem exps : 2 * ((p + 3) / 8 + (p + 3) / 8) = 2 + (p - 1) / 2 ∧ (p - 1) / 2 + (p - 1) / 2 = p - 1 := by
  decide

theorem p_odd : p % 2 = 1 := by decide

theorem neg_val {x : F} (hx : x ≠ 0) : (-x).val = p - x.val := by
  have h0 : x.val ≠ 0 := fun h => hx (Fin.ext h)
  have : (-x).val = (p - x.val) % p := rfl
  rw [this, Nat.mod_eq_of_lt (by have := x.isLt; omega)]

theorem sq_eq {r x : F} (h : r * r = x * x) : r = x ∨ r = -x := by
  have e : (r - x) * (r + x) = 0 := by grind
  rcases Prime.fin_mul_eq_zero Prime.p25519_prime e with e | e
  · exact .inl (by grind)
  · exact .inr (by grind)

/-- RFC 8032's root squares to `x * x` for every `x` on the curve at `y`. -/
theorem edRoot_sq {x y : F} (hon : OnCurve x y) : edRoot dNat sqrtM1 y * edRoot dNat sqrtM1 y = x * x := by
  have hp := Prime.p25519_prime
  have hu : y * y - 1 = x * x * (Fin.ofNat p dNat * (y * y) + 1) := by unfold OnCurve at hon; grind
  have hv : Fin.ofNat p dNat * (y * y) + 1 ≠ 0 := by
    intro h0
    rw [h0] at hu
    have hy : y * y = 1 := by grind
    rw [hy] at h0
    exact d_add_one (by grind)
  have hvw := fpow_inv hp hv
  have ha : (y * y - 1) * fpow (Fin.ofNat p dNat * (y * y) + 1) (p - 2) = x * x := by
    rw [hu]; grind
  unfold edRoot
  simp only [ha]
  by_cases hx : x = 0
  · subst hx
    have h0 : (0 : F) * 0 = 0 := by grind
    rw [h0, fpow_zero_base _ (by decide)]
    split <;> grind
  · -- `e = x ^ ((p - 1) / 2)` is `1` or `-1`
    have he : fpow x ((p - 1) / 2) * fpow x ((p - 1) / 2) = 1 := by
      rw [fpow_add, exps.2, fpow_fermat hp hx]
    have hr : fpow (x * x) ((p + 3) / 8) * fpow (x * x) ((p + 3) / 8) = x * x * fpow x ((p - 1) / 2) := by
      have hxx : x * x = fpow x 2 := (fpow_two x).symm
      rw [fpow_add, hxx, fpow_fpow, fpow_add, exps.1]
    have e1 : (fpow x ((p - 1) / 2) - 1) * (fpow x ((p - 1) / 2) + 1) = 0 := by grind
    rcases Prime.fin_mul_eq_zero hp e1 with e | e
    · have e' : fpow x ((p - 1) / 2) = 1 := by grind
      rw [e', show x * x * 1 = x * x by grind] at hr
      simp [hr]
    · have e' : fpow x ((p - 1) / 2) = -1 := by grind
      rw [e'] at hr
      have hne : ¬ (fpow (x * x) ((p + 3) / 8) * fpow (x * x) ((p + 3) / 8) = x * x) := by
        intro h
        rw [hr] at h
        have h2 : (2 : F) * (x * x) = 0 := by grind
        rcases Prime.fin_mul_eq_zero hp h2 with h3 | h3
        · exact two_ne_zero h3
        · rcases Prime.fin_mul_eq_zero hp h3 with h4 | h4 <;> exact hx h4
      simp only [hne, ite_false]
      have hi := sqrtM1_sq
      grind

/-- **The square root is the decoding.** On the curve, `y` and the parity of `x` (a bit `s`)
determine `x`, and `Run.edX` computes it. -/
theorem edX_eq {x y s : F} (hon : OnCurve x y) (_hs : s.val ≤ 1) (hpar : x.val % 2 = s.val) :
    Run.edX dNat sqrtM1 y s = x := by
  have hsq := edRoot_sq hon
  unfold Run.edX
  by_cases hx : x = 0
  · subst hx
    have hz : edRoot dNat sqrtM1 y * edRoot dNat sqrtM1 y = 0 := by rw [hsq]; grind
    have hr0 : edRoot dNat sqrtM1 y = 0 := by
      rcases Prime.fin_mul_eq_zero Prime.p25519_prime hz with h | h <;> exact h
    rw [hr0]
    split <;> grind
  · rcases sq_eq hsq with e | e
    · rw [e]; simp [hpar]
    · have hv := neg_val hx
      have hlt := x.isLt
      have h0 : x.val ≠ 0 := fun h => hx (Fin.ext h)
      have hodd := p_odd
      have hne : ¬ ((edRoot dNat sqrtM1 y).val % 2 = s.val) := by
        rw [e, hv]; omega
      simp only [e]; grind

/-! ## The order -/

/-- A linear gadget's terms. -/
def linOf {q : Nat} : Gadget q → List (Nat × Fin q)
  | .lin cs => cs
  | _ => []

/-- A program gadget's step. -/
def progOf {q : Nat} : Gadget q → Step q
  | .prog ins ops eqs _ => .prog ins ops eqs
  | _ => .prog [] [] []

/-- Slot `0` and the public bits. -/
def start : Nat := 2 ^ 1025 - 1

def head : List (Step p) :=
  [.lin (linOf (pack (q := p) (aSlots.take 255) yA)) yA (-1), .lin (linOf (pack (q := p) (rSlots.take 255) yR)) yR (-1),
    .hint (.edX dNat sqrtM1) [yA, 256] [xA], .hint (.edX dNat sqrtM1) [yR, 512] [xR],
    .hint (.bits 255) [xA] xaBits, .hint (.bits 255) [xR] xrBits,
    progOf negA, progOf subB,
    .lin [(1545, 1)] 1545 1, .lin [(1546, 1), (0, -1)] 1546 1, .lin [(1547, 1), (0, -1)] 1547 1]

def segs : List (Step p) := (List.range 128).map fun c => progOf (seg c)

def tailSteps : List (Step p) :=
  [progOf (eight xA yA x8A), progOf (eight xR yR x8R), .hint .inv [x8A] [invA], .hint .inv [x8R] [invR]]

/-- **The run order** of one signature's input vector. -/
def order : List (Step p) := head ++ segs ++ tailSteps

theorem order_ok : stepsOk start order = true := by decide +kernel

theorem order_covers : knownAfter start order = 2 ^ inSize - 1 := by decide +kernel

theorem bit_lt (a k : Nat) (hk : k < 64) : bit a k < 1025 := by
  unfold bit; split
  · omega
  · have := Nat.mod_lt (a - 4) (show 0 < 4 by decide); omega

theorem start_testBit (i : Nat) : start.testBit i = decide (i < 1025) := Nat.testBit_two_pow_sub_one ..

/-! ## Every step holds of a satisfying input -/

section Holds

variable {input : Nat → Fin p}

/-- The value of `x` is its packed bits, the first the sign. -/
theorem val_bits {sign xs : Nat} {extra : List Nat} (hlen : extra.length = 254) (h0 : input 0 = 1)
    (hsel : ∀ ops, SelBool bit input ops) (hb : Bits input (sign :: extra))
    (hpx : (pack (q := p) (sign :: extra) xs).Sem bit input)
    (hlx : (LtTree.cmpGadget (q := p) (sign :: extra) 8 p).Sem bit input) :
    (input xs).val = bitsVal input (sign :: extra) := by
  have lsx : (sign :: extra).length = 255 := by simp [hlen]
  have lx := LtTree.cmp_sound (k := 8) (by decide) (by rw [lsx]; decide) (by rw [lsx]; decide)
    (by rw [lsx]; decide) h0 hb (hsel _) hlx
  rw [pack_sound hpx, Fin.val_ofNat, Nat.mod_eq_of_lt lx]

theorem on_curve {x y : Nat} (hsel : ∀ ops, SelBool bit input ops) (hon : (onCurve x y).Sem bit input) :
    OnCurve (input x) (input y) := by
  have hz := (hon (hsel _)).2 10 (List.mem_singleton_self _)
  simp only [List.map_cons, List.map_nil] at hz
  rw [onCurveProg_eval] at hz
  exact hz

theorem decode_holds {sign xs ys : Nat} {extra : List Nat} (hlen : extra.length = 254) (h0 : input 0 = 1)
    (hsel : ∀ ops, SelBool bit input ops) (hb : Bits input (sign :: extra))
    (hpx : (pack (q := p) (sign :: extra) xs).Sem bit input)
    (hlx : (LtTree.cmpGadget (q := p) (sign :: extra) 8 p).Sem bit input)
    (hon : (onCurve xs ys).Sem bit input) :
    (Step.hint (q := p) (.edX dNat sqrtM1) [ys, sign] [xs]).Holds bit input ∧
      (Step.hint (q := p) (.bits 255) [xs] (sign :: extra)).Holds bit input := by
  have hv := val_bits hlen h0 hsel hb hpx hlx
  have hs : (input sign).val ≤ 1 := hb sign (List.mem_cons_self ..)
  constructor
  · simp only [Step.Holds, List.map_cons, List.map_nil, Hint.run, List.cons.injEq, and_true]
    refine (edX_eq (on_curve hsel hon) hs ?_).symm
    rw [hv]; simp only [bitsVal]; omega
  · have e := bits_holds (bit := bit) Prime.p25519_prime hb hv
    simpa [hlen] using e

theorem all_holds (h : circuit.Holds input) : ∀ s ∈ order, s.Holds bit input := by
  have mem : ∀ g, g ∈ gadgets → g.Sem bit input := compile_sound bit gadgets inSize _ _ input h
  have h0 : input 0 = 1 := h.1
  have hbF : ∀ s ∈ bitSlots, input s = 0 ∨ input s = 1 := fun s hm =>
    Prime.fin_idem Prime.p25519_prime (mem (.bool s) (mem_bool hm))
  have hbits : Bits input bitSlots := fun s hm => val_le_one (hbF s hm)
  have hsel : ∀ s k, k < 64 → input (bit s k) = 0 ∨ input (bit s k) = 1 := fun s k hk =>
    hbF _ (by rcases bit_mem s k hk with m | m <;> simp [bitSlots, m])
  have hselb : ∀ ops, SelBool bit input ops := selBool_of hsel
  have hbA : Bits input (256 :: xaExtra) := hbits.mono fun x hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | m
    · have : (256 : Nat) ∈ aSlots := mem_slots (by decide) (by decide)
      simp [bitSlots, this]
    · simp [bitSlots, m]
  have hbR : Bits input (512 :: xrExtra) := hbits.mono fun x hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | m
    · have : (512 : Nat) ∈ rSlots := mem_slots (by decide) (by decide)
      simp [bitSlots, this]
    · simp [bitSlots, m]
  have dA := decode_holds (sign := 256) (extra := xaExtra) (xs := xA) (ys := yA) (by simp [xaExtra, slots])
    h0 hselb hbA (mem _ (mem_packs (by simp [packs, xaBits]))) (mem _ (mem_cmps (by simp [cmps, xaBits])))
    (mem _ (mem_points (by simp [points])))
  have dR := decode_holds (sign := 512) (extra := xrExtra) (xs := xR) (ys := yR) (by simp [xrExtra, slots])
    h0 hselb hbR (mem _ (mem_packs (by simp [packs, xrBits]))) (mem _ (mem_cmps (by simp [cmps, xrBits])))
    (mem _ (mem_points (by simp [points])))
  have hinv : ∀ x i, (inv x i).Sem bit input → input x * input i = 1 := by
    intro x i hg
    have z := (hg (hselb _)).2 4 (List.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil] at z
    rw [Strict.invProg_eval] at z
    grind
  intro s hs
  simp only [order, head, segs, tailSteps, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hs
  rcases hs with ((hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs) | ⟨c, hc, hs⟩) | (hs | hs | hs | hs) <;> subst hs
  · exact lin_holds (mem (pack (aSlots.take 255) yA) (mem_packs (by simp [packs]))) (by decide +kernel) (by decide)
  · exact lin_holds (mem (pack (rSlots.take 255) yR) (mem_packs (by simp [packs]))) (by decide +kernel) (by decide)
  · exact dA.1
  · exact dR.1
  · exact dA.2
  · exact dR.2
  · exact prog_holds (mem negA (mem_points (by simp [points]))) (hselb _)
  · exact prog_holds (mem subB (mem_points (by simp [points]))) (hselb _)
  · exact lin_holds (mem _ (mem_q0 (by simp [q0]))) (by decide) (by decide)
  · exact lin_holds (mem _ (mem_q0 (by simp [q0]))) (by decide) (by decide)
  · exact lin_holds (mem _ (mem_q0 (by simp [q0]))) (by decide) (by decide)
  · exact prog_holds (mem (seg c) (mem_seg hc)) (hselb _)
  · exact prog_holds (mem (eight xA yA x8A) (mem_tail (by simp [tail]))) (hselb _)
  · exact prog_holds (mem (eight xR yR x8R) (mem_tail (by simp [tail]))) (hselb _)
  · exact inv_holds Prime.p25519_prime (hinv _ _ (mem (inv x8A invA) (mem_tail (by simp [tail]))))
  · exact inv_holds Prime.p25519_prime (hinv _ _ (mem (inv x8R invR) (mem_tail (by simp [tail]))))

/-- **Running the order reproduces every satisfying input.** For every input on which the
Ed25519 circuit holds and every vector `cur` that agrees with it on slot `0` and the public bits
(slots `1 .. 1024`: `A_enc`, `R_enc`, `k`, `S`), running `order` from `cur` gives the input on
every slot below `inSize`. So the prover computes a signature's whole input vector from its
public bits, and a signature whose vector this does not give satisfies no input of the circuit. -/
theorem run_eq (h : circuit.Holds input) (cur : Nat → Fin p) (hcur : ∀ i, i ≤ 1024 → cur i = input i) :
    ∀ i, i < inSize → runSteps bit order cur i = input i := by
  intro i hi
  refine runSteps_eq bit input order start cur (all_holds h) order_ok
    (fun a k hk => by rw [start_testBit]; simpa using bit_lt a k hk)
    (fun j hj => hcur j (by rw [start_testBit] at hj; simp at hj; omega)) i ?_
  rw [order_covers, Nat.testBit_two_pow_sub_one]; simpa using hi

end Holds

/-! ## The artifact -/

/-- The `QRN1` bytes the prover loads (`dsig-v2/crates/dsig-sidecar/circuits/ed25519.qrun`). -/
def artifact : ByteArray := Run.encode bit inSize (List.range 1025) order

end Dsig.Sidecar.Ed25519Run
