import PanZk.Zkvm.CycleWork

/-!
# A count-free cycle and a wide finite alternative

A phase bit chooses the Base or Step verifier but does not establish that
recursive Step ancestry terminates at Base. A hash fixed point is distinct
from a collision. The first example below has a locally supported Step
shell with no finite Base derivation, even with an injective identity hash.

The five-word counter then gives an exact, nonwrapping bound of 2^320−1.
The local extraction contract is one step only. Induction on the checked
counter recovers a finite Base ancestry without trusting a host verdict.
The field and Fiat–Shamir claims remain the assumptions of CycleSound.
-/
namespace PanZk.Zkvm.UnboundedCycle
open PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleWork PanZk.Zkvm.LineFold
set_option autoImplicit false

structure PhaseShell where
  phase : Bool
  state : Nat
  deriving DecidableEq

def base (x : PhaseShell) : Prop := x = ⟨false,0⟩
def next (child parent : PhaseShell) : Prop :=
  child.phase = true ∧ parent.phase = true ∧ child.state = parent.state

inductive Reaches : PhaseShell → Prop where
  | start : Reaches ⟨false,0⟩
  | push {child parent} : Reaches child → next child parent → Reaches parent

def accepted (x : PhaseShell) : Prop := x = ⟨true,1⟩

theorem accepted_locally_supported (x : PhaseShell) (h : accepted x) :
    base x ∨ ∃ child, accepted child ∧ next child x := by
  right
  exact ⟨⟨true,1⟩,rfl,by subst x; exact ⟨rfl,rfl,rfl⟩⟩

theorem reachable_only_base {x : PhaseShell} (h : Reaches x) : x = ⟨false,0⟩ := by
  induction h with
  | start => rfl
  | @push child parent _ step ih =>
    have no : False := by simpa [next,ih] using step.1
    exact no.elim

theorem local_does_not_imply_base : accepted ⟨true,1⟩ ∧ ¬ Reaches ⟨true,1⟩ := by
  refine ⟨rfl,?_⟩
  intro h
  have eq := reachable_only_base h
  cases eq

theorem injective_hash_can_have_fixed_point :
    Function.Injective (id : Nat → Nat) ∧ (id : Nat → Nat) 1 = 1 := by
  exact ⟨fun _ _ h => h,rfl⟩

abbrev Counter := Fin 5 → Word
def radix : Nat := 2^64

def value (w : Counter) : Nat :=
  (w 0).toNat + radix * (w 1).toNat + radix^2 * (w 2).toNat +
  radix^3 * (w 3).toNat + radix^4 * (w 4).toNat

/-- Semantic carry equations of the five independently checked word adders.
The Rust bit-gate-to-carry refinement is a separate lowering obligation. -/
structure WideRows (old new : Counter) where
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  first : (old 0).toNat + 1 = (new 0).toNat + radix*c1
  second : (old 1).toNat + c1 = (new 1).toNat + radix*c2
  third : (old 2).toNat + c2 = (new 2).toNat + radix*c3
  fourth : (old 3).toNat + c3 = (new 3).toNat + radix*c4
  final : (old 4).toNat + c4 = (new 4).toNat

/-- The actual two XOR/AND word equations for one Rust limb, after
the incoming and outgoing carry words have been shown to be bits. -/
def carryMask (b : Bool) : Word := (if b then 1#64 else 0#64) <<< 63

structure LimbGates (x y : Word) (cin cout : Bool) : Prop where
  low : (x ^^^ y).getLsbD 0 = cin
  ripple : x &&& (x ^^^ y) = ((x ^^^ y) >>> 1) ^^^ carryMask cout

theorem bit_word {w : Word} (h : w >>> 1 = 0#64) : w = 0#64 ∨ w = 1#64 := by
  have q := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at q
  change w.toNat / 2 = 0 at q
  have small : w.toNat < 2 := by omega
  have cases : w.toNat = 0 ∨ w.toNat = 1 := by omega
  rcases cases with z | o
  · left; exact BitVec.eq_of_toNat_eq (by simpa using z)
  · right; exact BitVec.eq_of_toNat_eq (by simpa using o)

/-- Raw Rust constraints before converting the two carry words to bits. -/
structure LimbRaw (x y cin cout : Word) : Prop where
  cinBit : cin >>> 1 = 0#64
  coutBit : cout >>> 1 = 0#64
  low : ((x ^^^ y) &&& 1#64) = cin
  ripple : x &&& (x ^^^ y) =
    (x >>> 1) ^^^ (y >>> 1) ^^^ (cout <<< 63)

theorem LimbRaw.toGates {x y cin cout : Word} (h : LimbRaw x y cin cout) :
    LimbGates x y (cin.getLsbD 0) (cout.getLsbD 0) := by
  have shift : (x ^^^ y) >>> 1 = (x >>> 1) ^^^ (y >>> 1) := by
    exact BitVec.ushiftRight_xor_distrib x y 1
  have mask : cout <<< 63 = carryMask (cout.getLsbD 0) := by
    rcases bit_word h.coutBit with z | o
    · simp [z,carryMask]
    · simp [o,carryMask]
  constructor
  · have eq := congrArg (fun v : Word => v.getLsbD 0) h.low
    simpa [BitVec.getLsbD_and] using eq
  · rw [shift,← mask]
    exact h.ripple

private theorem mask_low (b : Bool) (i : Nat) (hi : i < 63) :
    (carryMask b).getLsbD i = false := by
  cases b with
  | false => simp [carryMask]
  | true =>
    change (BitVec.ofNat 64 (2^63)).getLsbD i = false
    rw [BitVec.getLsbD_ofNat]
    simp [Nat.testBit_two_pow_of_ne (by omega : 63 ≠ i)]

private theorem mask_top (b : Bool) : (carryMask b).getLsbD 63 = b := by
  cases b <;> decide

theorem LimbGates.carryBits {x y : Word} {ci co : Bool} (g : LimbGates x y ci co) :
    (∀ i, i ≤ 63 → (x ^^^ y).getLsbD i = BitVec.carry i x 0#64 ci) ∧
    co = BitVec.carry 64 x 0#64 ci := by
  have bits (i : Nat) (hi : i ≤ 63) :
      (x ^^^ y).getLsbD i = BitVec.carry i x 0#64 ci := by
    induction i with
    | zero => simpa using g.low
    | succ i ih =>
      have h : i < 63 := by omega
      have row := congrArg (fun w : Word => w.getLsbD i) g.ripple
      simp only [BitVec.getLsbD_and,BitVec.getLsbD_xor,
        BitVec.getLsbD_ushiftRight,mask_low co i h,Bool.xor_false] at row
      rw [BitVec.carry_succ, ← ih (by omega)]
      simpa [Bool.atLeastTwo,Nat.add_comm 1 i] using row.symm
  constructor
  · exact bits
  · have row := congrArg (fun w : Word => w.getLsbD 63) g.ripple
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_xor,
      BitVec.getLsbD_ushiftRight,mask_top] at row
    rw [BitVec.carry_succ, ← bits 63 (by omega)]
    simpa [Bool.atLeastTwo] using row.symm

theorem LimbGates.exact {x y : Word} {ci co : Bool} (g : LimbGates x y ci co) :
    x.toNat + ci.toNat = y.toNat + radix * co.toNat := by
  obtain ⟨bits,top⟩ := g.carryBits
  have eq : y = x + 0#64 + BitVec.setWidth 64 (BitVec.ofBool ci) := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    rw [BitVec.getLsbD_add_add_bool hi x (0#64) ci]
    rw [← bits i (by omega)]
    simp only [BitVec.getLsbD_zero, BitVec.getLsbD_xor]
    cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  have hx : x.toNat < 2^64 := BitVec.toNat_lt_twoPow_of_le (Nat.le_refl 64)
  have hy : y.toNat = (x.toNat + ci.toNat) % 2^64 := by
    rw [eq]
    cases ci <;> simp [BitVec.toNat_add,Nat.mod_eq_of_lt hx]
  have carry : co = decide (x.toNat + ci.toNat ≥ 2^64) := by
    simpa [BitVec.carry_width] using top
  have hc : ci.toNat ≤ 1 := Bool.toNat_le ci
  unfold radix
  by_cases overflow : x.toNat + ci.toNat < 2^64
  · have cz : co = false := by
      rw [carry]
      have small : ¬ 2^64 ≤ x.toNat + ci.toNat := by omega
      simp [small]
    rw [cz] at *
    simp only [Bool.toNat_false,Nat.mul_zero,Nat.add_zero]
    rw [Nat.mod_eq_of_lt overflow] at hy
    omega
  · have cy : co = true := by
      rw [carry]
      have big : 2^64 ≤ x.toNat + ci.toNat := by omega
      simp [big]
    have sum : x.toNat + ci.toNat = 2^64 := by omega
    rw [cy]
    simp only [Bool.toNat_true,Nat.mul_one]
    rw [sum] at hy
    simp at hy
    omega

theorem WideRows.exact {old new : Counter} (h : WideRows old new) :
    value new = value old + 1 := by
  rcases h with ⟨c1,c2,c3,c4,h0,h1,h2,h3,h4⟩
  unfold value radix at *
  omega

theorem value_bound (w : Counter) : value w < 2^320 := by
  have b0 : (w 0).toNat < 2^64 := BitVec.toNat_lt_twoPow_of_le (Nat.le_refl 64)
  have b1 : (w 1).toNat < 2^64 := BitVec.toNat_lt_twoPow_of_le (Nat.le_refl 64)
  have b2 : (w 2).toNat < 2^64 := BitVec.toNat_lt_twoPow_of_le (Nat.le_refl 64)
  have b3 : (w 3).toNat < 2^64 := BitVec.toNat_lt_twoPow_of_le (Nat.le_refl 64)
  have b4 : (w 4).toNat < 2^64 := BitVec.toNat_lt_twoPow_of_le (Nat.le_refl 64)
  unfold value radix
  omega

theorem WideRows.nonwrapping {old new : Counter} (h : WideRows old new) :
    value old < 2^320 - 1 := by
  have n := value_bound new
  rw [h.exact] at n
  omega

/-- Five copies of the exact Rust word gate with a carried Boolean
overflow. The fifth gate fixes its carry-out to false. -/
structure WideGates (old new : Counter) where
  c1 : Bool
  c2 : Bool
  c3 : Bool
  c4 : Bool
  limb0 : LimbGates (old 0) (new 0) true c1
  limb1 : LimbGates (old 1) (new 1) c1 c2
  limb2 : LimbGates (old 2) (new 2) c2 c3
  limb3 : LimbGates (old 3) (new 3) c3 c4
  limb4 : LimbGates (old 4) (new 4) c4 false

/-- Five raw carry words, including the forced-zero final carry. -/
structure WideRaw (old new : Counter) where
  c1 : Word
  c2 : Word
  c3 : Word
  c4 : Word
  first : LimbRaw (old 0) (new 0) 1#64 c1
  second : LimbRaw (old 1) (new 1) c1 c2
  third : LimbRaw (old 2) (new 2) c2 c3
  fourth : LimbRaw (old 3) (new 3) c3 c4
  final : LimbRaw (old 4) (new 4) c4 0#64

def WideRaw.gates {old new : Counter} (g : WideRaw old new) : WideGates old new :=
  { c1 := g.c1.getLsbD 0
    c2 := g.c2.getLsbD 0
    c3 := g.c3.getLsbD 0
    c4 := g.c4.getLsbD 0
    limb0 := by simpa using g.first.toGates
    limb1 := g.second.toGates
    limb2 := g.third.toGates
    limb3 := g.fourth.toGates
    limb4 := by simpa using g.final.toGates }

def WideGates.rows {old new : Counter} (g : WideGates old new) :
    WideRows old new :=
  { c1 := g.c1.toNat
    c2 := g.c2.toNat
    c3 := g.c3.toNat
    c4 := g.c4.toNat
    first := by simpa using g.limb0.exact
    second := g.limb1.exact
    third := g.limb2.exact
    fourth := g.limb3.exact
    final := by simpa using g.limb4.exact }

theorem WideGates.exact {old new : Counter} (g : WideGates old new) :
    value new = value old + 1 := g.rows.exact

theorem WideGates.nonwrapping {old new : Counter} (g : WideGates old new) :
    value old < 2^320 - 1 := g.rows.nonwrapping

theorem WideRaw.exact {old new : Counter} (g : WideRaw old new) :
    value new = value old + 1 := g.gates.exact

def chooseKey {α : Type} (old : Counter) (baseKey stepKey : α) : α :=
  if value old = 0 then baseKey else stepKey

/-- The Rust OR row uses a XOR b XOR (a AND b), followed by six
right-shift OR rows. These lemmas avoid treating an OR witness as true
merely because the host assigned it. -/
def joinRow (a b out : Word) : Prop :=
  a &&& b = a ^^^ b ^^^ out

theorem joinRow.correct {a b out : Word} (h : joinRow a b out) :
    out = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  have e := congrArg (fun v : Word => v.getLsbD i) h
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_xor] at e
  simp only [BitVec.getLsbD_or]
  revert e
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases out.getLsbD i <;> decide

def shiftRow (x y : Word) (n : Nat) : Prop := joinRow x (x >>> n) y

theorem shiftRow.bits {x y : Word} {n : Nat} (h : shiftRow x y n) (i : Nat) :
    y.getLsbD i = (x.getLsbD i || x.getLsbD (i+n)) := by
  rw [h.correct,BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight]
  simp only [Nat.add_comm n i]

theorem shiftRow.zero {x y : Word} {n : Nat} (h : shiftRow x y n)
    (z : x = 0) : y = 0 := by
  rw [h.correct,z]
  simp

theorem shiftRow.back {x y : Word} {n : Nat} (h : shiftRow x y n)
    (zero : ∀ i, i < n → y.getLsbD i = false) :
    ∀ i, i < 2*n → x.getLsbD i = false := by
  intro i hi
  by_cases lt : i < n
  · have e := (h.bits i).symm.trans (zero i lt)
    exact (Bool.or_eq_false_iff.mp e).1
  · have e := (h.bits (i-n)).symm.trans (zero (i-n) (by omega))
    simpa only [Nat.sub_add_cancel (by omega : n ≤ i)] using
      (Bool.or_eq_false_iff.mp e).2

structure SelectRows (old : Counter) (baseKey stepKey selected : Digest) : Prop where
  zero : value old = 0 → selected = baseKey
  nonzero : value old ≠ 0 → selected = stepKey

theorem SelectRows.correct {old : Counter} {baseKey stepKey selected : Digest}
    (h : SelectRows old baseKey stepKey selected) :
    selected = chooseKey old baseKey stepKey := by
  unfold chooseKey
  split
  · exact h.zero ‹_›
  · exact h.nonzero ‹_›

/-- A live high limb, even with the low word zero, selects Step. -/
theorem SelectRows.high_limb_step {old : Counter} {baseKey stepKey selected : Digest}
    (h : SelectRows old baseKey stepKey selected) (nz : old 4 ≠ 0#64) :
    selected = stepKey := by
  apply h.nonzero
  intro zero
  have top : (old 4).toNat = 0 := by
    unfold value radix at zero
    omega
  exact nz (BitVec.eq_of_toNat_eq top)

/-- The four word-OR rows, six shift reductions and final low-bit row
from cycle_key_wide.rs. -/
structure SelectorGates (old : Counter) where
  o1 : Word
  o2 : Word
  o3 : Word
  o4 : Word
  r32 : Word
  r16 : Word
  r8 : Word
  r4 : Word
  r2 : Word
  r1 : Word
  selected : Word
  j1 : joinRow (old 0) (old 1) o1
  j2 : joinRow o1 (old 2) o2
  j3 : joinRow o2 (old 3) o3
  j4 : joinRow o3 (old 4) o4
  s32 : shiftRow o4 r32 32
  s16 : shiftRow r32 r16 16
  s8 : shiftRow r16 r8 8
  s4 : shiftRow r8 r4 4
  s2 : shiftRow r4 r2 2
  s1 : shiftRow r2 r1 1
  bit : r1 &&& 1#64 = selected

theorem SelectorGates.selected_eq {old : Counter} (g : SelectorGates old) :
    g.selected = if value old = 0 then 0#64 else 1#64 := by
  have source : g.o4 = ((((old 0 ||| old 1) ||| old 2) ||| old 3) ||| old 4) := by
    rw [g.j4.correct,g.j3.correct,g.j2.correct,g.j1.correct]
  have toValue (z : g.o4 = 0#64) : value old = 0 := by
    rw [source] at z
    simp only [BitVec.or_eq_zero_iff] at z
    rcases z with ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩
    simp [value,a,b,c,d,e]
  split
  · rename_i zero
    have v0 : (old 0).toNat = 0 := by unfold value radix at zero; omega
    have v1 : (old 1).toNat = 0 := by unfold value radix at zero; omega
    have v2 : (old 2).toNat = 0 := by unfold value radix at zero; omega
    have v3 : (old 3).toNat = 0 := by unfold value radix at zero; omega
    have v4 : (old 4).toNat = 0 := by unfold value radix at zero; omega
    have a : old 0 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using v0)
    have b : old 1 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using v1)
    have c : old 2 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using v2)
    have d : old 3 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using v3)
    have e : old 4 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using v4)
    have z : g.o4 = 0#64 := by simp [source,a,b,c,d,e]
    have rr : g.r1 = 0#64 :=
      g.s1.zero (g.s2.zero (g.s4.zero (g.s8.zero (g.s16.zero (g.s32.zero z)))))
    rw [← g.bit,rr]
    rfl
  · rename_i nz
    have low : g.r1.getLsbD 0 = true := by
      cases bit : g.r1.getLsbD 0 with
      | true => rfl
      | false =>
        have bits : ∀ i, i < 64 → g.o4.getLsbD i = false :=
          g.s32.back (g.s16.back (g.s8.back (g.s4.back (g.s2.back
            (g.s1.back (by
              intro i hi
              have idx : i = 0 := by omega
              subst i
              exact bit))))))
        have z : g.o4 = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq_iff.mpr
          intro i hi
          simpa using bits i hi
        exact (nz (toValue z)).elim
    rw [← g.bit,BitVec.and_one_eq_setWidth_ofBool_getLsbD,low]
    rfl

/-- The sign broadcast and seven word-select rows complete the key
choice after all five count words have contributed to the OR. -/
structure KeyGates (old : Counter) (baseKey stepKey selectedKey : Digest) where
  selector : SelectorGates old
  sign : Word
  broadcast : sign = selector.selected <<< 63
  mux : ∀ i, ((sign.sshiftRight 63) &&&
    (stepKey i ^^^ baseKey i)) = selectedKey i ^^^ baseKey i

theorem KeyGates.correct {old : Counter} {baseKey stepKey selectedKey : Digest}
    (g : KeyGates old baseKey stepKey selectedKey) :
    selectedKey = chooseKey old baseKey stepKey := by
  funext i
  unfold chooseKey
  apply (BitVec.xor_left_inj (baseKey i)).mp
  rw [← g.mux i,g.broadcast,g.selector.selected_eq]
  split
  · change 0#64 &&& _ = (baseKey i) ^^^ (baseKey i)
    simp
  · change BitVec.allOnes 64 &&& _ = (stepKey i) ^^^ (baseKey i)
    exact BitVec.allOnes_and

variable {A : Type}

/-- Accepted proof equations after excluding the algebraic line failure.
The step premise is the local extractor's child shell, not a verdict from
the producer or a global ancestry assumption. -/
structure Contract (base : A → Prop) (step : A → A → Prop) where
  shell : Counter → A → Prop
  atZero : ∀ c a, shell c a → value c = 0 → base a
  atStep : ∀ c a, shell c a → value c ≠ 0 →
    ∃ d b, ∃ _gates : WideRaw d c, shell d b ∧ step b a

inductive History (base : A → Prop) (step : A → A → Prop) : Nat → A → Prop where
  | start {a} : base a → History base step 0 a
  | push {n b a} : History base step n b → step b a → History base step (n+1) a

/-- Every accepted shell has finite Base ancestry, for any representable
five-limb count. No phase-only or hash-only fixed point can pass the
strictly decreasing counter extracted from each Step. -/
theorem Contract.ancestry {base : A → Prop} {step : A → A → Prop}
    (contract : UnboundedCycle.Contract base step) (c : Counter) (a : A)
    (accepted : contract.shell c a) : History base step (value c) a := by
  have derive (n : Nat) : ∀ c a, value c = n → contract.shell c a →
      History base step n a := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro c a eq shell
      by_cases z : n = 0
      · have zero : value c = 0 := by omega
        simpa [z] using (History.start (contract.atZero c a shell zero))
      · obtain ⟨d,b,gates,child,edge⟩ := contract.atStep c a shell (by omega)
        have inc := gates.exact
        have less : value d < n := by omega
        have previous := ih (value d) less d b rfl child
        rw [← eq,inc]
        exact .push previous edge
  exact derive (value c) c a rfl accepted

/-- Two field draws per Step. This counts the algebraic failure event
only when a single nonanticipating play bounds each first escape.
Division by `|S|^(2*n+1)` gives at most `81*n/|S|`.
Fiat–Shamir and primitive proof soundness are separate assumptions. -/
theorem line_risk (S : List E) (n : Nat) (bad : List E → Bool)
    (start : bad [] = false)
    (one : ∀ pre, pre.length < 2*n → bad pre = false →
      (S.filter fun t => bad (pre ++ [t])).length ≤ budget pre.length) :
    ((Dsig.Piop.Twist.tuples S (2*n)).filter bad).length * S.length ≤
      81*n*S.length^(2*n) := by
  have bound := Dsig.Piop.Twist.rbr_count S bad budget (2*n) one
    (2*n) [] (by simp) start
  rw [Dsig.Piop.Twist.countLive_eq_filter_length] at bound
  simpa only [List.nil_append,List.length_nil,budget_pairs] using bound

set_option exponentiation.threshold 321 in
theorem field_risk (n : Nat) (bad : List E → Bool)
    (start : bad [] = false)
    (one : ∀ pre, pre.length < 2*n → bad pre = false →
      (Dsig.BinField.BinExt320.elems.filter fun t => bad (pre ++ [t])).length ≤
        budget pre.length) :
    ((Dsig.Piop.Twist.tuples Dsig.BinField.BinExt320.elems (2*n)).filter bad).length * 2^320 ≤
      81*n*(2^320)^(2*n) := by
  have h := line_risk Dsig.BinField.BinExt320.elems n bad start one
  rw [Dsig.BinField.BinExt320.length_elems] at h
  exact h

/-- At fewer than 2^64 Steps the line-only union bound is below
2^-249 over GF(2^320). The 2^320 counter limit alone does not give a
useful uniform security estimate at its far end. -/
theorem useful_depth (n : Nat) (small : n < 2^64) : 81*n*2^249 < 2^320 := by
  omega

#assert_std_axioms accepted_locally_supported reachable_only_base
  local_does_not_imply_base injective_hash_can_have_fixed_point
  bit_word LimbRaw.toGates LimbGates.carryBits LimbGates.exact
  WideRaw.gates WideRaw.exact WideRows.exact value_bound
  WideRows.nonwrapping WideGates.rows WideGates.exact WideGates.nonwrapping
  joinRow.correct shiftRow.bits shiftRow.zero shiftRow.back
  SelectRows.correct SelectRows.high_limb_step SelectorGates.selected_eq KeyGates.correct
  Contract.ancestry line_risk field_risk useful_depth

end PanZk.Zkvm.UnboundedCycle
