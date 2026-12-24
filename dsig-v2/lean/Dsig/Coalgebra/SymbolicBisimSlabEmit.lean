import Dsig.Compiler.SlabCircuit
import Dsig.Compiler.SlabGadgets
import Dsig.Compiler.SlabKeccak
import Dsig.Coalgebra.SymbolicBisimUpTo

/-!
# `Dsig.Coalgebra.SymbolicBisimSlabEmit` — one joint trace of two fixed vaults as a `SlabCircuit`

`upgradeGateCircuit numRows chain` is an `SLBC` v1 circuit about two machines that are written here,
`oldVaultStep` and `splitVaultStep`. A proof shows that whoever made it knows a limit at most the floor
and `numRows` transitions, each a step of both machines with one observation. It admits no upgrade: no
key, program or class is in its statement, and transitions on which two machines agree are not a
simulation. That the second machine refines the first for all calls is a theorem about these two
(`SymbolicBisimUpTo`), which the circuit does not check. An account's upgrade is admitted by
`PanZk.ZkLean.UpgradeFloor`. `exit_live` is a private word that the rows pin to 1.

* words `0 ..< 8`: `floor_limit, init_old_bal, new_limit, limit_slack, init_hot, init_cold,
  exit_live, final_exit_payout`;
* words `rowBase r ..< rowBase r + 25` (`rowBase r = 8 + 25 r`), one block per transition row:
  `hot, cold, bal_old, amt, hot_next, cold_next, bal_old_next, is_dep, is_spend, is_rebal, is_exit,
  m_dep, m_spend, m_rebal, m_exit, dep_amt, dep_cold_next, dep_bal_next, sp_amt, sp_limit_slack,
  sp_hot_next, sp_bal_next, reb_amt, reb_cold_next, reb_hot_next`;
* four salt words at `saltBase numRows = 8 + 25 numRows`;
* a one-block `TurboSHAKE12` commitment at `commitBase numRows = 12 + 25 numRows` over
  `"SYM_BISIM_UPG_V1" ‖ new_limit ‖ init_hot ‖ init_cold ‖ exit_live ‖ salt`.

Public statement: `floor_limit`, `init_old_bal`, and the seven commitment words.

`upgradeGateCircuit_sound` turns satisfaction into `GateSpec`: the limit does not escalate, the
initial split is coupled to the old balance, exits are live, and every row is one step of both
`splitVaultStep new_limit` and `oldVaultStep floor_limit` with the same observation.
`upgradeGate_chained_exec` composes the rows of a chained gate into one execution of each machine
with a common observable trace, and `upgradeGate_chained_safety_floor` reads the floor off it.
-/

namespace Dsig.Coalgebra.SymbolicBisimSlabEmit

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabKeccak

set_option autoImplicit false

/-! ## Row lists -/

/-- Every row of `rows` holds on the trace `w`. -/
def SatAll (rows : List SlabAndRow) (w : Nat → BitVec 64) : Prop := ∀ r ∈ rows, r.Sat w

/-- Every row of `rows` mentions only words below `n`. -/
def BoundAll (rows : List SlabAndRow) (n : Nat) : Prop := ∀ r ∈ rows, r.Bounded n

theorem satAll_nil (w : Nat → BitVec 64) : SatAll [] w ↔ True := by simp [SatAll]

theorem satAll_cons (r : SlabAndRow) (rs : List SlabAndRow) (w : Nat → BitVec 64) :
    SatAll (r :: rs) w ↔ r.Sat w ∧ SatAll rs w := List.forall_mem_cons

theorem satAll_append (a b : List SlabAndRow) (w : Nat → BitVec 64) :
    SatAll (a ++ b) w ↔ SatAll a w ∧ SatAll b w := List.forall_mem_append

theorem satAll_flatMap {α : Type} (l : List α) (f : α → List SlabAndRow) (w : Nat → BitVec 64) :
    SatAll (l.flatMap f) w ↔ ∀ x ∈ l, SatAll (f x) w := by
  constructor
  · intro h x hx r hr
    exact h r (List.mem_flatMap.2 ⟨x, hx, hr⟩)
  · intro h r hr
    obtain ⟨x, hx, hr'⟩ := List.mem_flatMap.1 hr
    exact h x hx r hr'

theorem boundAll_nil (n : Nat) : BoundAll [] n := by simp [BoundAll]

theorem boundAll_cons (r : SlabAndRow) (rs : List SlabAndRow) (n : Nat) :
    BoundAll (r :: rs) n ↔ r.Bounded n ∧ BoundAll rs n := List.forall_mem_cons

theorem boundAll_append (a b : List SlabAndRow) (n : Nat) :
    BoundAll (a ++ b) n ↔ BoundAll a n ∧ BoundAll b n := List.forall_mem_append

theorem boundAll_flatMap {α : Type} (l : List α) (f : α → List SlabAndRow) (n : Nat) :
    BoundAll (l.flatMap f) n ↔ ∀ x ∈ l, BoundAll (f x) n := by
  constructor
  · intro h x hx r hr
    exact h r (List.mem_flatMap.2 ⟨x, hx, hr⟩)
  · intro h r hr
    obtain ⟨x, hx, hr'⟩ := List.mem_flatMap.1 hr
    exact h x hx r hr'

/-! ## Gate rows -/

/-- `w x = w y`. -/
def eqWordsRow (x y : Nat) : SlabAndRow :=
  ⟨SlabLin.zero, SlabLin.zero, (SlabLin.word x).xor (SlabLin.word y)⟩

/-- `w x = 1`. -/
def pinOneRow (x : Nat) : SlabAndRow :=
  ⟨SlabLin.zero, SlabLin.zero, (SlabLin.word x).xor (SlabLin.const 1#64)⟩

/-- `w m &&& (w x ^^^ w y) = 0`. -/
def maskedEqRow (m x y : Nat) : SlabAndRow :=
  ⟨SlabLin.word m, (SlabLin.word x).xor (SlabLin.word y), SlabLin.zero⟩

/-- `w m &&& w x = 0`. -/
def maskedZeroRow (m x : Nat) : SlabAndRow :=
  ⟨SlabLin.word m, SlabLin.word x, SlabLin.zero⟩

/-- `w f` has no bit above bit `0`. -/
def boolRow (f : Nat) : SlabAndRow :=
  ⟨SlabLin.word f, SlabLin.const (~~~(1#64)), SlabLin.zero⟩

/-- `w m ^^^ (w m <<< 1) ^^^ w f = 0`: for a boolean `w f`, `w m` is its 64-bit broadcast. -/
def broadcastRow (f m : Nat) : SlabAndRow :=
  ⟨SlabLin.zero, SlabLin.zero,
    ((SlabLin.word m).xor (sl1 m)).xor (SlabLin.word f)⟩

/-- `w out = w x &&& w m`. -/
def andSelRow (x m out : Nat) : SlabAndRow :=
  ⟨SlabLin.word x, SlabLin.word m, SlabLin.word out⟩

/-- `w a ^^^ w b ^^^ w c ^^^ w d = 1`. -/
def oneHotSumRow (a b c d : Nat) : SlabAndRow :=
  ⟨SlabLin.zero, SlabLin.zero,
    ((((SlabLin.word a).xor (SlabLin.word b)).xor (SlabLin.word c)).xor (SlabLin.word d)).xor
      (SlabLin.const 1#64)⟩

/-- `w e &&& (w l ^^^ 1) = 0`. -/
def exitNeedsLiveRow (e l : Nat) : SlabAndRow :=
  ⟨SlabLin.word e, (SlabLin.word l).xor (SlabLin.const 1#64), SlabLin.zero⟩

theorem zero_and_xor {C : BitVec 64} : (0#64 &&& 0#64) ^^^ C = 0#64 ↔ C = 0#64 := by
  rw [BitVec.and_self, BitVec.zero_xor]

theorem and_xor_zero {A B : BitVec 64} : (A &&& B) ^^^ 0#64 = 0#64 ↔ A &&& B = 0#64 := by
  rw [BitVec.xor_zero]

theorem eqWordsRow_sat (x y : Nat) (w : Nat → BitVec 64) :
    (eqWordsRow x y).Sat w ↔ w x = w y := by
  simp only [eqWordsRow, SlabAndRow.Sat, eval_xor, eval_word, eval_zero]
  exact zero_and_xor.trans BitVec.xor_eq_zero_iff

theorem pinOneRow_sat (x : Nat) (w : Nat → BitVec 64) :
    (pinOneRow x).Sat w ↔ w x = 1#64 := by
  simp only [pinOneRow, SlabAndRow.Sat, eval_xor, eval_word, eval_zero, eval_const]
  exact zero_and_xor.trans BitVec.xor_eq_zero_iff

theorem maskedEqRow_sat (m x y : Nat) (w : Nat → BitVec 64) :
    (maskedEqRow m x y).Sat w ↔ w m &&& (w x ^^^ w y) = 0#64 := by
  simp only [maskedEqRow, SlabAndRow.Sat, eval_xor, eval_word, eval_zero]
  exact and_xor_zero

theorem maskedZeroRow_sat (m x : Nat) (w : Nat → BitVec 64) :
    (maskedZeroRow m x).Sat w ↔ w m &&& w x = 0#64 := by
  simp only [maskedZeroRow, SlabAndRow.Sat, eval_word, eval_zero]
  exact and_xor_zero

theorem boolRow_sat (f : Nat) (w : Nat → BitVec 64) :
    (boolRow f).Sat w ↔ w f &&& ~~~(1#64) = 0#64 := by
  simp only [boolRow, SlabAndRow.Sat, eval_word, eval_zero, eval_const]
  exact and_xor_zero

theorem broadcastRow_sat (f m : Nat) (w : Nat → BitVec 64) :
    (broadcastRow f m).Sat w ↔ (w m ^^^ (w m <<< 1)) ^^^ w f = 0#64 := by
  simp only [broadcastRow, SlabAndRow.Sat, eval_xor, eval_word, eval_zero, eval_sl1]
  exact zero_and_xor

theorem andSelRow_sat (x m out : Nat) (w : Nat → BitVec 64) :
    (andSelRow x m out).Sat w ↔ w x &&& w m = w out := by
  simp only [andSelRow, SlabAndRow.Sat, eval_word]
  exact BitVec.xor_eq_zero_iff

theorem oneHotSumRow_sat (a b c d : Nat) (w : Nat → BitVec 64) :
    (oneHotSumRow a b c d).Sat w ↔ (((w a ^^^ w b) ^^^ w c) ^^^ w d) ^^^ 1#64 = 0#64 := by
  simp only [oneHotSumRow, SlabAndRow.Sat, eval_xor, eval_word, eval_zero, eval_const]
  exact zero_and_xor

theorem exitNeedsLiveRow_sat (e l : Nat) (w : Nat → BitVec 64) :
    (exitNeedsLiveRow e l).Sat w ↔ w e &&& (w l ^^^ 1#64) = 0#64 := by
  simp only [exitNeedsLiveRow, SlabAndRow.Sat, eval_xor, eval_word, eval_zero, eval_const]
  exact and_xor_zero

instance (x y z : BitVec 64) : Decidable (carryEq x y z) := by
  unfold carryEq; infer_instance

/-! ## Boolean flags and broadcast masks -/

theorem bool_of_mask {f : BitVec 64} (h : f &&& ~~~(1#64) = 0#64) : f = 0#64 ∨ f = 1#64 := by
  have hb : ∀ i : Nat, 0 < i → f.getLsbD i = false := by
    intro i hi
    by_cases hi64 : i < 64
    · have h' : (f &&& ~~~(1#64)).getLsbD i = false := by rw [h]; exact BitVec.getLsbD_zero
      have hne : i ≠ 0 := by omega
      have h1 : (1#64).getLsbD i = false := by simp [hne]
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not, h1] at h'
      revert h'
      cases f.getLsbD i <;> simp [hi64]
    · exact BitVec.getLsbD_of_ge f i (by omega)
  cases h0 : f.getLsbD 0 with
  | false =>
    left
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · rw [h0]; simp
    · rw [hb i hp]; simp
  | true =>
    right
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · rw [h0]; simp
    · have hne : i ≠ 0 := by omega
      rw [hb i hp]; simp [hne]

theorem broadcast_bits {m f : BitVec 64} (h : (m ^^^ (m <<< 1)) ^^^ f = 0#64)
    (hf : ∀ i : Nat, 0 < i → f.getLsbD i = false) :
    ∀ i : Nat, i < 64 → m.getLsbD i = f.getLsbD 0 := by
  have hbit : ∀ i : Nat,
      ((m.getLsbD i ^^ (decide (i < 64) && !decide (i < 1) && m.getLsbD (i - 1))) ^^
        f.getLsbD i) = false := by
    intro i
    have h' : ((m ^^^ (m <<< 1)) ^^^ f).getLsbD i = false := by
      rw [h]; exact BitVec.getLsbD_zero
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft] at h'
    exact h'
  intro i
  induction i with
  | zero =>
    intro _
    have h' := hbit 0
    revert h'
    cases m.getLsbD 0 <;> cases f.getLsbD 0 <;> simp
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    have hfi := hf (i + 1) (by omega)
    have h' := hbit (i + 1)
    rw [hfi, Nat.add_sub_cancel] at h'
    rw [← ih']
    revert h'
    cases m.getLsbD (i + 1) <;> cases m.getLsbD i <;> simp [hi]

/-- A boolean flag and its broadcast mask: `(0, 0)` or `(1, all ones)`. -/
theorem flag_mask {f m : BitVec 64} (hb : f &&& ~~~(1#64) = 0#64)
    (hm : (m ^^^ (m <<< 1)) ^^^ f = 0#64) :
    (f = 0#64 ∧ m = 0#64) ∨ (f = 1#64 ∧ m = BitVec.allOnes 64) := by
  rcases bool_of_mask hb with hf | hf
  · left
    refine ⟨hf, ?_⟩
    have hbits := broadcast_bits hm (by intro i _; rw [hf]; exact BitVec.getLsbD_zero)
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hbits i hi, hf, BitVec.getLsbD_zero, BitVec.getLsbD_zero]
  · right
    refine ⟨hf, ?_⟩
    have hbits := broadcast_bits hm (by
      intro i hi
      have hne : i ≠ 0 := by omega
      rw [hf]; simp [hne])
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hbits i hi, hf, BitVec.getLsbD_allOnes]
    simp [hi]

theorem mask_of_one {f m : BitVec 64} (hb : f &&& ~~~(1#64) = 0#64)
    (hm : (m ^^^ (m <<< 1)) ^^^ f = 0#64) (hf : f = 1#64) : m = BitVec.allOnes 64 := by
  rcases flag_mask hb hm with ⟨h0, _⟩ | ⟨_, h⟩
  · rw [hf] at h0
    exact absurd h0 (by decide)
  · exact h

theorem meq_allOnes {m x y : BitVec 64} (hm : m = BitVec.allOnes 64)
    (h : m &&& (x ^^^ y) = 0#64) : x = y := by
  rw [hm, BitVec.allOnes_and] at h
  exact BitVec.xor_eq_zero_iff.1 h

theorem mzero_allOnes {m x : BitVec 64} (hm : m = BitVec.allOnes 64)
    (h : m &&& x = 0#64) : x = 0#64 := by
  rw [hm, BitVec.allOnes_and] at h
  exact h

theorem sel_allOnes {m x out : BitVec 64} (hm : m = BitVec.allOnes 64)
    (h : x &&& m = out) : out = x := by
  rw [hm, BitVec.and_allOnes] at h
  exact h.symm

/-- Four pairwise disjoint booleans XOR-ing to `1`: exactly one of them is `1`. -/
theorem oneHot4 {a b c d : BitVec 64}
    (ha : a = 0#64 ∨ a = 1#64) (hb : b = 0#64 ∨ b = 1#64)
    (hc : c = 0#64 ∨ c = 1#64) (hd : d = 0#64 ∨ d = 1#64)
    (hab : a &&& b = 0#64) (hac : a &&& c = 0#64) (had : a &&& d = 0#64)
    (hbc : b &&& c = 0#64) (hbd : b &&& d = 0#64) (hcd : c &&& d = 0#64)
    (hsum : (((a ^^^ b) ^^^ c) ^^^ d) ^^^ 1#64 = 0#64) :
    (a = 1#64 ∧ b = 0#64 ∧ c = 0#64 ∧ d = 0#64) ∨
    (a = 0#64 ∧ b = 1#64 ∧ c = 0#64 ∧ d = 0#64) ∨
    (a = 0#64 ∧ b = 0#64 ∧ c = 1#64 ∧ d = 0#64) ∨
    (a = 0#64 ∧ b = 0#64 ∧ c = 0#64 ∧ d = 1#64) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> revert hab hac had hbc hbd hcd hsum <;> decide

/-! ## 64-bit arithmetic from natural-number equations -/

theorem bv_add_of_nat {a b c : BitVec 64} (h : a.toNat + b.toNat = c.toNat) : a + b = c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, h]
  exact Nat.mod_eq_of_lt c.isLt

theorem bv_sub_of_nat {a b c : BitVec 64} (h : a.toNat + b.toNat = c.toNat) : c - a = b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  rw [BitVec.toNat_sub]
  omega

/-! ## The gate core -/

/-- First word of transition row `r`. -/
def rowBase (r : Nat) : Nat := 8 + 25 * r

/-- Which enforcement rows are emitted. `GateFlags.strict` is the gate; every other value is a
falsifier fixture. -/
structure GateFlags where
  limitFloor : Bool
  depositNoOverflow : Bool
  exitLiveness : Bool
  deriving DecidableEq, Repr

def GateFlags.strict : GateFlags := ⟨true, true, true⟩

/-- `new_limit + limit_slack = floor_limit`. -/
def limitRows : Bool → List SlabAndRow
  | true => addNoOverflowRows 2 3 0
  | false => []

/-- `exit_live = 1`. -/
def exitPinRows : Bool → List SlabAndRow
  | true => [pinOneRow 6]
  | false => []

/-- Deposit sums `cold + dep_amt = dep_cold_next`, `bal_old + dep_amt = dep_bal_next`. -/
def depositRows (b : Nat) : Bool → List SlabAndRow
  | true => addNoOverflowRows (b + 1) (b + 15) (b + 16) ++ addNoOverflowRows (b + 2) (b + 15) (b + 17)
  | false => [addCarryRow (b + 1) (b + 15) (b + 16), addCarryRow (b + 2) (b + 15) (b + 17)]

/-- Row `0` starts at `(init_hot, init_cold, init_old_bal)`; a chained row starts where the
previous one ended. -/
def linkRows : Nat → Bool → List SlabAndRow
  | 0, _ => [eqWordsRow 8 4, eqWordsRow 9 5, eqWordsRow 10 1]
  | r + 1, true =>
    [eqWordsRow (rowBase (r + 1)) (rowBase r + 4), eqWordsRow (rowBase (r + 1) + 1) (rowBase r + 5),
     eqWordsRow (rowBase (r + 1) + 2) (rowBase r + 6)]
  | _ + 1, false => []

/-- The constraints of one transition row whose 25 words start at `b`. -/
def transitionRows (b : Nat) (depositNoOverflow : Bool) : List SlabAndRow :=
  addNoOverflowRows b (b + 1) (b + 2) ++
  (addNoOverflowRows (b + 4) (b + 5) (b + 6) ++
  ([boolRow (b + 7), broadcastRow (b + 7) (b + 11),
    boolRow (b + 8), broadcastRow (b + 8) (b + 12),
    boolRow (b + 9), broadcastRow (b + 9) (b + 13),
    boolRow (b + 10), broadcastRow (b + 10) (b + 14),
    maskedZeroRow (b + 7) (b + 8), maskedZeroRow (b + 7) (b + 9), maskedZeroRow (b + 7) (b + 10),
    maskedZeroRow (b + 8) (b + 9), maskedZeroRow (b + 8) (b + 10), maskedZeroRow (b + 9) (b + 10),
    oneHotSumRow (b + 7) (b + 8) (b + 9) (b + 10),
    andSelRow (b + 3) (b + 11) (b + 15)] ++
  (depositRows b depositNoOverflow ++
  ([maskedEqRow (b + 11) (b + 4) b, maskedEqRow (b + 11) (b + 5) (b + 16),
    maskedEqRow (b + 11) (b + 6) (b + 17),
    andSelRow (b + 3) (b + 12) (b + 18)] ++
  (addNoOverflowRows (b + 18) (b + 19) 2 ++
  (addNoOverflowRows (b + 18) (b + 20) b ++
  (addNoOverflowRows (b + 18) (b + 21) (b + 2) ++
  ([maskedEqRow (b + 12) (b + 4) (b + 20), maskedEqRow (b + 12) (b + 5) (b + 1),
    maskedEqRow (b + 12) (b + 6) (b + 21),
    andSelRow (b + 3) (b + 13) (b + 22)] ++
  (addNoOverflowRows (b + 22) (b + 23) (b + 1) ++
  (addNoOverflowRows b (b + 22) (b + 24) ++
  [maskedEqRow (b + 13) (b + 4) (b + 24), maskedEqRow (b + 13) (b + 5) (b + 23),
   maskedEqRow (b + 13) (b + 6) (b + 2),
   maskedZeroRow (b + 14) (b + 4), maskedZeroRow (b + 14) (b + 5), maskedZeroRow (b + 14) (b + 6),
   exitNeedsLiveRow (b + 10) 6]))))))))))

/-- After the last row: `hot_next + cold_next = final_exit_payout = bal_old_next`. -/
def finalRows (r n : Nat) : List SlabAndRow :=
  if r + 1 = n then
    addNoOverflowRows (rowBase r + 4) (rowBase r + 5) 7 ++ [eqWordsRow 7 (rowBase r + 6)]
  else []

/-- The gate constraints over words `0 ..< 8 + 25 * numRows`. -/
def upgradeGateCore (numRows : Nat) (chain : Bool) (flags : GateFlags) : List SlabAndRow :=
  limitRows flags.limitFloor ++
  (addNoOverflowRows 4 5 1 ++
  ([boolRow 6] ++
  (exitPinRows flags.exitLiveness ++
  (List.range numRows).flatMap fun r =>
    linkRows r chain ++ (transitionRows (rowBase r) flags.depositNoOverflow ++ finalRows r numRows))))

/-! ## Exact semantics of the core -/

theorem satAll_add (a b s : Nat) (w : Nat → BitVec 64) :
    SatAll (addNoOverflowRows a b s) w ↔ (w a).toNat + (w b).toNat = (w s).toNat :=
  addNoOverflowRows_sat_iff w a b s

def LimitSem (w : Nat → BitVec 64) : Bool → Prop
  | true => (w 2).toNat + (w 3).toNat = (w 0).toNat
  | false => True

def ExitPinSem (w : Nat → BitVec 64) : Bool → Prop
  | true => w 6 = 1#64
  | false => True

def DepositSem (w : Nat → BitVec 64) (b : Nat) : Bool → Prop
  | true => (w (b + 1)).toNat + (w (b + 15)).toNat = (w (b + 16)).toNat ∧
      (w (b + 2)).toNat + (w (b + 15)).toNat = (w (b + 17)).toNat
  | false => carryEq (w (b + 1)) (w (b + 15)) (w (b + 16)) ∧
      carryEq (w (b + 2)) (w (b + 15)) (w (b + 17))

def LinkSem (w : Nat → BitVec 64) : Nat → Bool → Prop
  | 0, _ => w 8 = w 4 ∧ w 9 = w 5 ∧ w 10 = w 1
  | r + 1, true =>
    w (rowBase (r + 1)) = w (rowBase r + 4) ∧ w (rowBase (r + 1) + 1) = w (rowBase r + 5) ∧
      w (rowBase (r + 1) + 2) = w (rowBase r + 6)
  | _ + 1, false => True

/-- The constraints of `transitionRows b dep`, one conjunct per gadget, in emission order. -/
def TransSem (w : Nat → BitVec 64) (b : Nat) (dep : Bool) : Prop :=
  (w b).toNat + (w (b + 1)).toNat = (w (b + 2)).toNat ∧
  (w (b + 4)).toNat + (w (b + 5)).toNat = (w (b + 6)).toNat ∧
  w (b + 7) &&& ~~~(1#64) = 0#64 ∧
  (w (b + 11) ^^^ (w (b + 11) <<< 1)) ^^^ w (b + 7) = 0#64 ∧
  w (b + 8) &&& ~~~(1#64) = 0#64 ∧
  (w (b + 12) ^^^ (w (b + 12) <<< 1)) ^^^ w (b + 8) = 0#64 ∧
  w (b + 9) &&& ~~~(1#64) = 0#64 ∧
  (w (b + 13) ^^^ (w (b + 13) <<< 1)) ^^^ w (b + 9) = 0#64 ∧
  w (b + 10) &&& ~~~(1#64) = 0#64 ∧
  (w (b + 14) ^^^ (w (b + 14) <<< 1)) ^^^ w (b + 10) = 0#64 ∧
  w (b + 7) &&& w (b + 8) = 0#64 ∧
  w (b + 7) &&& w (b + 9) = 0#64 ∧
  w (b + 7) &&& w (b + 10) = 0#64 ∧
  w (b + 8) &&& w (b + 9) = 0#64 ∧
  w (b + 8) &&& w (b + 10) = 0#64 ∧
  w (b + 9) &&& w (b + 10) = 0#64 ∧
  (((w (b + 7) ^^^ w (b + 8)) ^^^ w (b + 9)) ^^^ w (b + 10)) ^^^ 1#64 = 0#64 ∧
  w (b + 3) &&& w (b + 11) = w (b + 15) ∧
  DepositSem w b dep ∧
  w (b + 11) &&& (w (b + 4) ^^^ w b) = 0#64 ∧
  w (b + 11) &&& (w (b + 5) ^^^ w (b + 16)) = 0#64 ∧
  w (b + 11) &&& (w (b + 6) ^^^ w (b + 17)) = 0#64 ∧
  w (b + 3) &&& w (b + 12) = w (b + 18) ∧
  (w (b + 18)).toNat + (w (b + 19)).toNat = (w 2).toNat ∧
  (w (b + 18)).toNat + (w (b + 20)).toNat = (w b).toNat ∧
  (w (b + 18)).toNat + (w (b + 21)).toNat = (w (b + 2)).toNat ∧
  w (b + 12) &&& (w (b + 4) ^^^ w (b + 20)) = 0#64 ∧
  w (b + 12) &&& (w (b + 5) ^^^ w (b + 1)) = 0#64 ∧
  w (b + 12) &&& (w (b + 6) ^^^ w (b + 21)) = 0#64 ∧
  w (b + 3) &&& w (b + 13) = w (b + 22) ∧
  (w (b + 22)).toNat + (w (b + 23)).toNat = (w (b + 1)).toNat ∧
  (w b).toNat + (w (b + 22)).toNat = (w (b + 24)).toNat ∧
  w (b + 13) &&& (w (b + 4) ^^^ w (b + 24)) = 0#64 ∧
  w (b + 13) &&& (w (b + 5) ^^^ w (b + 23)) = 0#64 ∧
  w (b + 13) &&& (w (b + 6) ^^^ w (b + 2)) = 0#64 ∧
  w (b + 14) &&& w (b + 4) = 0#64 ∧
  w (b + 14) &&& w (b + 5) = 0#64 ∧
  w (b + 14) &&& w (b + 6) = 0#64 ∧
  w (b + 10) &&& (w 6 ^^^ 1#64) = 0#64

def FinalSem (w : Nat → BitVec 64) (b : Nat) : Prop :=
  (w (b + 4)).toNat + (w (b + 5)).toNat = (w 7).toNat ∧ w 7 = w (b + 6)

/-- What the rows of `upgradeGateCore numRows chain flags` say, gadget by gadget. -/
def CoreSem (numRows : Nat) (chain : Bool) (flags : GateFlags) (w : Nat → BitVec 64) : Prop :=
  LimitSem w flags.limitFloor ∧
  (w 4).toNat + (w 5).toNat = (w 1).toNat ∧
  w 6 &&& ~~~(1#64) = 0#64 ∧
  ExitPinSem w flags.exitLiveness ∧
  ∀ r, r < numRows →
    LinkSem w r chain ∧ TransSem w (rowBase r) flags.depositNoOverflow ∧
      (r + 1 = numRows → FinalSem w (rowBase r))

theorem limitRows_sat (flag : Bool) (w : Nat → BitVec 64) :
    SatAll (limitRows flag) w ↔ LimitSem w flag := by
  cases flag
  · simp only [limitRows, LimitSem, satAll_nil]
  · simp only [limitRows, LimitSem, satAll_add]

theorem exitPinRows_sat (flag : Bool) (w : Nat → BitVec 64) :
    SatAll (exitPinRows flag) w ↔ ExitPinSem w flag := by
  cases flag
  · simp only [exitPinRows, ExitPinSem, satAll_nil]
  · simp only [exitPinRows, ExitPinSem, satAll_cons, satAll_nil, pinOneRow_sat, and_true]

theorem depositRows_sat (b : Nat) (flag : Bool) (w : Nat → BitVec 64) :
    SatAll (depositRows b flag) w ↔ DepositSem w b flag := by
  cases flag
  · simp only [depositRows, DepositSem, satAll_cons, satAll_nil, addCarryRow_sat_iff, and_true]
  · simp only [depositRows, DepositSem, satAll_append, satAll_add]

theorem linkRows_sat (r : Nat) (chain : Bool) (w : Nat → BitVec 64) :
    SatAll (linkRows r chain) w ↔ LinkSem w r chain := by
  cases r <;> cases chain <;>
    simp only [linkRows, LinkSem, satAll_cons, satAll_nil, eqWordsRow_sat, and_true]

theorem transitionRows_sat (b : Nat) (dep : Bool) (w : Nat → BitVec 64) :
    SatAll (transitionRows b dep) w ↔ TransSem w b dep := by
  simp only [transitionRows, TransSem, satAll_append, satAll_cons, satAll_nil, satAll_add,
    boolRow_sat, broadcastRow_sat, maskedZeroRow_sat, oneHotSumRow_sat, andSelRow_sat,
    depositRows_sat, maskedEqRow_sat, exitNeedsLiveRow_sat, and_true, and_assoc]

theorem finalRows_sat (r n : Nat) (w : Nat → BitVec 64) :
    SatAll (finalRows r n) w ↔ (r + 1 = n → FinalSem w (rowBase r)) := by
  unfold finalRows
  by_cases h : r + 1 = n
  · rw [ite_eq_left h]
    simp only [FinalSem, satAll_append, satAll_cons, satAll_nil, satAll_add, eqWordsRow_sat,
      and_true]
    exact ⟨fun hs _ => hs, fun hs => hs h⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ hc => absurd hc h, fun _ => (satAll_nil w).2 trivial⟩

theorem upgradeGateCore_sat (numRows : Nat) (chain : Bool) (flags : GateFlags)
    (w : Nat → BitVec 64) :
    SatAll (upgradeGateCore numRows chain flags) w ↔ CoreSem numRows chain flags w := by
  simp only [upgradeGateCore, CoreSem, satAll_append, satAll_cons, satAll_nil, satAll_flatMap,
    List.mem_range, satAll_add, limitRows_sat, exitPinRows_sat, boolRow_sat, linkRows_sat,
    transitionRows_sat, finalRows_sat, and_true]

/-! ## One transition row, arithmetically -/

/-- A transition row is exactly one of: a deposit that does not overflow, a spend within the new
limit and the hot balance, a sum-preserving rebalance out of cold, or an exit draining
everything; before and after, `hot + cold = bal_old` without overflow. -/
def RowArith (w : Nat → BitVec 64) (b : Nat) : Prop :=
  (w b).toNat + (w (b + 1)).toNat = (w (b + 2)).toNat ∧
  (w (b + 4)).toNat + (w (b + 5)).toNat = (w (b + 6)).toNat ∧
  ((w (b + 7) = 1#64 ∧ w (b + 8) = 0#64 ∧ w (b + 9) = 0#64 ∧ w (b + 10) = 0#64 ∧
      w (b + 4) = w b ∧
      (w (b + 1)).toNat + (w (b + 3)).toNat = (w (b + 5)).toNat ∧
      (w (b + 2)).toNat + (w (b + 3)).toNat = (w (b + 6)).toNat) ∨
   (w (b + 7) = 0#64 ∧ w (b + 8) = 1#64 ∧ w (b + 9) = 0#64 ∧ w (b + 10) = 0#64 ∧
      (w (b + 3)).toNat ≤ (w 2).toNat ∧
      (w (b + 3)).toNat + (w (b + 4)).toNat = (w b).toNat ∧
      w (b + 5) = w (b + 1) ∧
      (w (b + 3)).toNat + (w (b + 6)).toNat = (w (b + 2)).toNat) ∨
   (w (b + 7) = 0#64 ∧ w (b + 8) = 0#64 ∧ w (b + 9) = 1#64 ∧ w (b + 10) = 0#64 ∧
      (w (b + 3)).toNat + (w (b + 5)).toNat = (w (b + 1)).toNat ∧
      (w b).toNat + (w (b + 3)).toNat = (w (b + 4)).toNat ∧
      w (b + 6) = w (b + 2)) ∨
   (w (b + 7) = 0#64 ∧ w (b + 8) = 0#64 ∧ w (b + 9) = 0#64 ∧ w (b + 10) = 1#64 ∧
      w (b + 4) = 0#64 ∧ w (b + 5) = 0#64 ∧ w (b + 6) = 0#64))

theorem transSem_rowArith {w : Nat → BitVec 64} {b : Nat} (h : TransSem w b true) :
    RowArith w b := by
  obtain ⟨hpre, hpost, hbd, hmd, hbs, hms, hbr, hmr, hbe, hme, hds, hdr, hde, hsr, hse, hre, hsum,
    hdamt, ⟨hdc, hdb⟩, hdh, hdcn, hdbn, hsamt, hsl, hsh, hsb, hshn, hscn, hsbn, hramt, hrc, hrh,
    hrhn, hrcn, hrbn, hxh, hxc, hxb, _⟩ := h
  refine ⟨hpre, hpost, ?_⟩
  rcases oneHot4 (bool_of_mask hbd) (bool_of_mask hbs) (bool_of_mask hbr) (bool_of_mask hbe)
    hds hdr hde hsr hse hre hsum with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩
  · have hm := mask_of_one hbd hmd h1
    have e := sel_allOnes hm hdamt
    rw [e] at hdc hdb
    have ec := meq_allOnes hm hdcn
    have eb := meq_allOnes hm hdbn
    rw [← ec] at hdc
    rw [← eb] at hdb
    exact Or.inl ⟨h1, h2, h3, h4, meq_allOnes hm hdh, hdc, hdb⟩
  · have hm := mask_of_one hbs hms h2
    have e := sel_allOnes hm hsamt
    rw [e] at hsl hsh hsb
    have eh := meq_allOnes hm hshn
    have eb := meq_allOnes hm hsbn
    rw [← eh] at hsh
    rw [← eb] at hsb
    exact Or.inr (Or.inl ⟨h1, h2, h3, h4, by omega, hsh, meq_allOnes hm hscn, hsb⟩)
  · have hm := mask_of_one hbr hmr h3
    have e := sel_allOnes hm hramt
    rw [e] at hrc hrh
    have eh := meq_allOnes hm hrhn
    have ec := meq_allOnes hm hrcn
    rw [← ec] at hrc
    rw [← eh] at hrh
    exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, hrc, hrh, meq_allOnes hm hrbn⟩))
  · have hm := mask_of_one hbe hme h4
    exact Or.inr (Or.inr (Or.inr
      ⟨h1, h2, h3, h4, mzero_allOnes hm hxh, mzero_allOnes hm hxc, mzero_allOnes hm hxb⟩))

/-! ## One transition row, as a step of both vault machines -/

/-- The operation tag selected by the one-hot flags of the row at `b`. -/
def rowTag (w : Nat → BitVec 64) (b : Nat) : Word64 :=
  if w (b + 7) = 1#64 then opTagDeposit
  else if w (b + 8) = 1#64 then opTagSpend
  else if w (b + 9) = 1#64 then opTagRebalance
  else opTagExit

/-- The operation `#[tag, amt]` of the row at `b`. -/
def rowOp (w : Nat → BitVec 64) (b : Nat) : WordOp := #[rowTag w b, w (b + 3)]

/-- The observation both machines emit on the row at `b`. -/
def rowObs (w : Nat → BitVec 64) (b : Nat) : WordObs :=
  if w (b + 7) = 1#64 then #[opTagDeposit, w (b + 3), w (b + 6)]
  else if w (b + 8) = 1#64 then #[opTagSpend, w (b + 3), w (b + 6)]
  else if w (b + 9) = 1#64 then #[opTagRebalance, BitVec.ofNat 64 0, w (b + 6)]
  else #[opTagExit, w (b + 2), BitVec.ofNat 64 0]

theorem split_deposit (limit hot cold amt : Word64)
    (h : hot.toNat + cold.toNat + amt.toNat < 2 ^ 64) :
    splitVaultStep limit #[hot, cold] #[opTagDeposit, amt] =
      some (#[hot, cold + amt], #[opTagDeposit, amt, hot + (cold + amt)]) := by
  simp [splitVaultStep, h]

theorem split_spend (limit hot cold amt : Word64)
    (h : amt.toNat ≤ limit.toNat ∧ amt.toNat ≤ hot.toNat ∧ hot.toNat + cold.toNat < 2 ^ 64) :
    splitVaultStep limit #[hot, cold] #[opTagSpend, amt] =
      some (#[hot - amt, cold], #[opTagSpend, amt, hot - amt + cold]) := by
  simp [splitVaultStep, opTagSpend, opTagDeposit, h]

theorem split_rebalance (limit hot cold amt : Word64)
    (h : hot.toNat + cold.toNat < 2 ^ 64) (ha : amt.toNat ≤ cold.toNat) :
    splitVaultStep limit #[hot, cold] #[opTagRebalance, amt] =
      some (#[hot + amt, cold - amt],
        #[opTagRebalance, BitVec.ofNat 64 0, hot + amt + (cold - amt)]) := by
  simp [splitVaultStep, opTagSpend, opTagDeposit, opTagRebalance, h, ha]

theorem split_exit (limit hot cold amt : Word64) (h : hot.toNat + cold.toNat < 2 ^ 64) :
    splitVaultStep limit #[hot, cold] #[opTagExit, amt] =
      some (#[BitVec.ofNat 64 0, BitVec.ofNat 64 0],
        #[opTagExit, hot + cold, BitVec.ofNat 64 0]) := by
  simp [splitVaultStep, opTagSpend, opTagDeposit, opTagRebalance, opTagExit, h]

theorem old_deposit (limit bal amt : Word64) (h : bal.toNat + amt.toNat < 2 ^ 64) :
    oldVaultStep limit #[bal] #[opTagDeposit, amt] =
      some (#[bal + amt], #[opTagDeposit, amt, bal + amt]) := by
  simp [oldVaultStep, h]

theorem old_spend (limit bal amt : Word64)
    (h : amt.toNat ≤ limit.toNat ∧ amt.toNat ≤ bal.toNat) :
    oldVaultStep limit #[bal] #[opTagSpend, amt] =
      some (#[bal - amt], #[opTagSpend, amt, bal - amt]) := by
  simp [oldVaultStep, opTagSpend, opTagDeposit, h]

theorem old_rebalance (limit bal amt : Word64) :
    oldVaultStep limit #[bal] #[opTagRebalance, amt] =
      some (#[bal], #[opTagRebalance, BitVec.ofNat 64 0, bal]) := by
  simp [oldVaultStep, opTagSpend, opTagDeposit, opTagRebalance]

theorem old_exit (limit bal amt : Word64) :
    oldVaultStep limit #[bal] #[opTagExit, amt] =
      some (#[BitVec.ofNat 64 0], #[opTagExit, bal, BitVec.ofNat 64 0]) := by
  simp [oldVaultStep, opTagSpend, opTagDeposit, opTagRebalance, opTagExit]

/-- A row is a step of the split vault under `new_limit` and of the old vault under
`floor_limit`, from coupled states to coupled states, emitting the same observation. -/
theorem rowArith_steps {w : Nat → BitVec 64} {b : Nat} (h : RowArith w b)
    (hlim : (w 2).toNat ≤ (w 0).toNat) :
    splitVaultStep (w 2) #[w b, w (b + 1)] (rowOp w b) =
        some (#[w (b + 4), w (b + 5)], rowObs w b) ∧
      oldVaultStep (w 0) #[w (b + 2)] (rowOp w b) = some (#[w (b + 6)], rowObs w b) := by
  obtain ⟨hpre, hpost, hcase⟩ := h
  have hbal := (w (b + 2)).isLt
  have hbal' := (w (b + 6)).isLt
  have n01 : ¬ ((0#64 : BitVec 64) = 1#64) := by decide
  rcases hcase with ⟨h1, _, _, _, hh, hc, hb⟩ | ⟨h1, h2, _, _, hl, hh, hc, hb⟩ |
    ⟨h1, h2, h3, _, hc, hh, hb⟩ | ⟨h1, h2, h3, _, hh, hc, hb⟩
  · have etag : rowOp w b = #[opTagDeposit, w (b + 3)] := by simp [rowOp, rowTag, h1]
    have eobs : rowObs w b = #[opTagDeposit, w (b + 3), w (b + 6)] := by simp [rowObs, h1]
    have e1 : w (b + 1) + w (b + 3) = w (b + 5) := bv_add_of_nat hc
    have e2 : w b + w (b + 5) = w (b + 6) := by rw [← hh]; exact bv_add_of_nat hpost
    have e3 : w (b + 2) + w (b + 3) = w (b + 6) := bv_add_of_nat hb
    rw [etag, eobs, split_deposit _ _ _ _ (by omega), old_deposit _ _ _ (by omega), e1, e2, e3, hh]
    exact ⟨rfl, rfl⟩
  · have etag : rowOp w b = #[opTagSpend, w (b + 3)] := by simp [rowOp, rowTag, h1, h2, n01]
    have eobs : rowObs w b = #[opTagSpend, w (b + 3), w (b + 6)] := by
      simp [rowObs, h1, h2, n01]
    have e1 : w b - w (b + 3) = w (b + 4) := bv_sub_of_nat hh
    have e2 : w (b + 4) + w (b + 1) = w (b + 6) := by rw [← hc]; exact bv_add_of_nat hpost
    have e3 : w (b + 2) - w (b + 3) = w (b + 6) := bv_sub_of_nat hb
    rw [etag, eobs, split_spend _ _ _ _ ⟨hl, by omega, by omega⟩,
      old_spend _ _ _ ⟨by omega, by omega⟩, e1, e2, e3, hc]
    exact ⟨rfl, rfl⟩
  · have etag : rowOp w b = #[opTagRebalance, w (b + 3)] := by
      simp [rowOp, rowTag, h1, h2, h3, n01]
    have eobs : rowObs w b = #[opTagRebalance, BitVec.ofNat 64 0, w (b + 6)] := by
      simp [rowObs, h1, h2, h3, n01]
    have e1 : w b + w (b + 3) = w (b + 4) := bv_add_of_nat hh
    have e2 : w (b + 1) - w (b + 3) = w (b + 5) := bv_sub_of_nat hc
    have e3 : w (b + 4) + w (b + 5) = w (b + 6) := bv_add_of_nat hpost
    rw [etag, eobs, split_rebalance _ _ _ _ (by omega) (by omega), old_rebalance, e1, e2, e3, hb]
    exact ⟨rfl, rfl⟩
  · have etag : rowOp w b = #[opTagExit, w (b + 3)] := by
      simp [rowOp, rowTag, h1, h2, h3, n01]
    have eobs : rowObs w b = #[opTagExit, w (b + 2), BitVec.ofNat 64 0] := by
      simp [rowObs, h1, h2, h3, n01]
    have e1 : w b + w (b + 1) = w (b + 2) := bv_add_of_nat hpre
    rw [etag, eobs, split_exit _ _ _ _ (by omega), old_exit, e1, hh, hc, hb]
    exact ⟨rfl, rfl⟩

/-! ## The gate specification -/

/-- What a satisfying trace of the gate core means. -/
structure GateSpec (numRows : Nat) (chain : Bool) (w : Nat → BitVec 64) : Prop where
  /-- The upgraded spend limit does not exceed the floor. -/
  limit_le : (w 2).toNat ≤ (w 0).toNat
  /-- `init_hot + init_cold = init_old_bal`, without overflow. -/
  init_coupled : (w 4).toNat + (w 5).toNat = (w 1).toNat
  /-- Exits are live. -/
  exit_live : w 6 = 1#64
  /-- Row `0` starts at the initial state. -/
  anchor : 0 < numRows → w 8 = w 4 ∧ w 9 = w 5 ∧ w 10 = w 1
  /-- Every row is one of the four coupled transitions. -/
  rows : ∀ r, r < numRows → RowArith w (rowBase r)
  /-- Every row is a step of both machines with the same observation. -/
  steps : ∀ r, r < numRows →
    splitVaultStep (w 2) #[w (rowBase r), w (rowBase r + 1)] (rowOp w (rowBase r)) =
        some (#[w (rowBase r + 4), w (rowBase r + 5)], rowObs w (rowBase r)) ∧
      oldVaultStep (w 0) #[w (rowBase r + 2)] (rowOp w (rowBase r)) =
        some (#[w (rowBase r + 6)], rowObs w (rowBase r))
  /-- With `chain`, each row starts where the previous one ended. -/
  chained : chain = true → ∀ r, r + 1 < numRows →
    w (rowBase (r + 1)) = w (rowBase r + 4) ∧ w (rowBase (r + 1) + 1) = w (rowBase r + 5) ∧
      w (rowBase (r + 1) + 2) = w (rowBase r + 6)
  /-- The state after the last row can pay out its whole balance. -/
  final_payout : ∀ r, r + 1 = numRows →
    (w (rowBase r + 4)).toNat + (w (rowBase r + 5)).toNat = (w 7).toNat ∧
      w 7 = w (rowBase r + 6)

theorem coreSem_gateSpec {numRows : Nat} {chain : Bool} {w : Nat → BitVec 64}
    (h : CoreSem numRows chain GateFlags.strict w) : GateSpec numRows chain w := by
  obtain ⟨hlim, hinit, _, hlive, hrows⟩ := h
  have hlim' : (w 2).toNat ≤ (w 0).toNat := by
    have : (w 2).toNat + (w 3).toNat = (w 0).toNat := hlim
    omega
  have hra : ∀ r, r < numRows → RowArith w (rowBase r) := fun r hr =>
    transSem_rowArith (hrows r hr).2.1
  exact
    { limit_le := hlim'
      init_coupled := hinit
      exit_live := hlive
      anchor := fun hn => (hrows 0 hn).1
      rows := hra
      steps := fun r hr => rowArith_steps (hra r hr) hlim'
      chained := by
        intro hc r hr
        have := (hrows (r + 1) hr).1
        rw [hc] at this
        exact this
      final_payout := fun r hr => (hrows r (by omega)).2.2 hr }

/-- Soundness of the gate core. -/
theorem upgradeGateCore_sound {numRows : Nat} {chain : Bool} {w : Nat → BitVec 64}
    (h : SatAll (upgradeGateCore numRows chain GateFlags.strict) w) : GateSpec numRows chain w :=
  coreSem_gateSpec ((upgradeGateCore_sat numRows chain GateFlags.strict w).1 h)

/-! ## Chained rows are one execution of each machine -/

theorem exec_chain {S Op Obs : Type} (m : DetSymMachine S Op Obs) (pre post : Nat → S)
    (op : Nat → Op) (obs : Nat → Obs) (n : Nat)
    (hstep : ∀ r, r < n → m.step (pre r) (op r) = some (post r, obs r))
    (hlink : ∀ r, r + 1 < n → pre (r + 1) = post r) :
    ∀ k s, s + k < n →
      m.exec (pre s) ((List.range' s (k + 1)).map op) =
        some (post (s + k), (List.range' s (k + 1)).map fun r => (op r, obs r)) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    have h1 := hstep s (by omega)
    show m.exec (pre s) [op s] = some (post s, [(op s, obs s)])
    simp only [DetSymMachine.exec, h1]
  | succ k ih =>
    intro s hs
    have h1 := hstep s (by omega)
    have h2 := ih (s + 1) (by omega)
    have e : s + 1 + k = s + (k + 1) := by omega
    rw [e, hlink s (by omega)] at h2
    rw [List.range'_succ, List.map_cons, List.map_cons]
    simp only [DetSymMachine.exec, h1, h2]

/-- The operations of rows `0 ..< numRows`. -/
def gateOps (numRows : Nat) (w : Nat → BitVec 64) : List WordOp :=
  (List.range' 0 numRows).map fun r => rowOp w (rowBase r)

/-- The common observable trace of rows `0 ..< numRows`. -/
def gateTrace (numRows : Nat) (w : Nat → BitVec 64) : ObsTrace WordOp WordObs :=
  (List.range' 0 numRows).map fun r => (rowOp w (rowBase r), rowObs w (rowBase r))

/-- A chained gate trace is one execution of the split vault from `(init_hot, init_cold)` under
`new_limit` and one execution of the old vault from `init_old_bal` under `floor_limit`, both
emitting `gateTrace`, ending in the last row's post-state. -/
theorem upgradeGate_chained_exec {n : Nat} {w : Nat → BitVec 64} (h : GateSpec (n + 1) true w) :
    (splitVaultMachine (w 4) (w 5) (w 2)).exec #[w 4, w 5] (gateOps (n + 1) w) =
        some (#[w (rowBase n + 4), w (rowBase n + 5)], gateTrace (n + 1) w) ∧
      (oldVaultMachine (w 1) (w 0)).exec #[w 1] (gateOps (n + 1) w) =
        some (#[w (rowBase n + 6)], gateTrace (n + 1) w) := by
  obtain ⟨a8, a9, a10⟩ := h.anchor (by omega)
  have hb0 : rowBase 0 = 8 := rfl
  constructor
  · have := exec_chain (splitVaultMachine (w 4) (w 5) (w 2)).toDet
      (fun r => #[w (rowBase r), w (rowBase r + 1)])
      (fun r => #[w (rowBase r + 4), w (rowBase r + 5)])
      (fun r => rowOp w (rowBase r)) (fun r => rowObs w (rowBase r)) (n + 1)
      (fun r hr => (h.steps r hr).1)
      (fun r hr => by
        obtain ⟨c1, c2, _⟩ := h.chained rfl r hr
        show #[w (rowBase (r + 1)), w (rowBase (r + 1) + 1)] = _
        rw [c1, c2])
      n 0 (by omega)
    simp only [hb0, Nat.zero_add, a8, a9] at this
    exact this
  · have := exec_chain (oldVaultMachine (w 1) (w 0)).toDet
      (fun r => #[w (rowBase r + 2)])
      (fun r => #[w (rowBase r + 6)])
      (fun r => rowOp w (rowBase r)) (fun r => rowObs w (rowBase r)) (n + 1)
      (fun r hr => (h.steps r hr).2)
      (fun r hr => by
        obtain ⟨_, _, c3⟩ := h.chained rfl r hr
        show #[w (rowBase (r + 1) + 2)] = _
        rw [c3])
      n 0 (by omega)
    simp only [hb0, Nat.zero_add, a10] at this
    exact this

/-- The trace of a chained gate obeys the floor's safety predicate from `init_old_bal`. -/
theorem upgradeGate_chained_safety_floor {n : Nat} {w : Nat → BitVec 64}
    (h : GateSpec (n + 1) true w) :
    vaultTraceSafetyFloor (w 0) (w 1) (gateTrace (n + 1) w) :=
  (oldVault_satisfies_safety_floor (w 1) (w 0) _ _ _ _ (upgradeGate_chained_exec h).2).1

/-! ## Boundedness -/

theorem eqWordsRow_bounded {x y n : Nat} (hx : x < n) (hy : y < n) :
    (eqWordsRow x y).Bounded n := by
  simp [eqWordsRow, SlabAndRow.Bounded, SlabLin.Bounded, SlabLin.xor, SlabLin.word, SlabLin.zero,
    hx, hy]

theorem pinOneRow_bounded {x n : Nat} (hx : x < n) : (pinOneRow x).Bounded n := by
  simp [pinOneRow, SlabAndRow.Bounded, SlabLin.Bounded, SlabLin.xor, SlabLin.word, SlabLin.zero,
    SlabLin.const, hx]

theorem maskedEqRow_bounded {m x y n : Nat} (hm : m < n) (hx : x < n) (hy : y < n) :
    (maskedEqRow m x y).Bounded n := by
  simp [maskedEqRow, SlabAndRow.Bounded, SlabLin.Bounded, SlabLin.xor, SlabLin.word, SlabLin.zero,
    hm, hx, hy]

theorem maskedZeroRow_bounded {m x n : Nat} (hm : m < n) (hx : x < n) :
    (maskedZeroRow m x).Bounded n := by
  simp [maskedZeroRow, SlabAndRow.Bounded, SlabLin.Bounded, SlabLin.word, SlabLin.zero, hm, hx]

theorem boolRow_bounded {f n : Nat} (hf : f < n) : (boolRow f).Bounded n := by
  simp [boolRow, SlabAndRow.Bounded, SlabLin.Bounded, SlabLin.word, SlabLin.zero, SlabLin.const,
    hf]

theorem broadcastRow_bounded {f m n : Nat} (hf : f < n) (hm : m < n) :
    (broadcastRow f m).Bounded n := by
  simp [broadcastRow, SlabAndRow.Bounded, SlabLin.Bounded, SlabLin.xor, SlabLin.word,
    SlabLin.zero, SlabLin.shift, sl1, hf, hm]

theorem andSelRow_bounded {x m out n : Nat} (hx : x < n) (hm : m < n) (ho : out < n) :
    (andSelRow x m out).Bounded n := by
  simp [andSelRow, SlabAndRow.Bounded, SlabLin.Bounded, SlabLin.word, hx, hm, ho]

theorem oneHotSumRow_bounded {a b c d n : Nat} (ha : a < n) (hb : b < n) (hc : c < n)
    (hd : d < n) : (oneHotSumRow a b c d).Bounded n := by
  simp [oneHotSumRow, SlabAndRow.Bounded, SlabLin.Bounded, SlabLin.xor, SlabLin.word,
    SlabLin.zero, SlabLin.const, ha, hb, hc, hd]

theorem exitNeedsLiveRow_bounded {e l n : Nat} (he : e < n) (hl : l < n) :
    (exitNeedsLiveRow e l).Bounded n := by
  simp [exitNeedsLiveRow, SlabAndRow.Bounded, SlabLin.Bounded, SlabLin.xor, SlabLin.word,
    SlabLin.zero, SlabLin.const, he, hl]

theorem addCarryRow_bounded {a b s n : Nat} (ha : a < n) (hb : b < n) (hs : s < n) :
    (addCarryRow a b s).Bounded n :=
  addNoOverflowRows_bounded ha hb hs _ (by simp [addNoOverflowRows])

theorem boundAll_add {a b s n : Nat} (ha : a < n) (hb : b < n) (hs : s < n) :
    BoundAll (addNoOverflowRows a b s) n :=
  addNoOverflowRows_bounded ha hb hs

theorem transitionRows_bounded (b : Nat) (dep : Bool) (n : Nat) (hb : b + 25 ≤ n) :
    BoundAll (transitionRows b dep) n := by
  cases dep <;>
    simp only [transitionRows, depositRows, boundAll_append, boundAll_cons] <;>
    repeat' (with_reducible apply And.intro)
  all_goals
    first
      | with_reducible exact boundAll_nil n
      | (with_reducible apply boundAll_add) <;> omega
      | (with_reducible apply maskedEqRow_bounded) <;> omega
      | (with_reducible apply maskedZeroRow_bounded) <;> omega
      | (with_reducible apply boolRow_bounded) <;> omega
      | (with_reducible apply broadcastRow_bounded) <;> omega
      | (with_reducible apply andSelRow_bounded) <;> omega
      | (with_reducible apply oneHotSumRow_bounded) <;> omega
      | (with_reducible apply exitNeedsLiveRow_bounded) <;> omega
      | (with_reducible apply addCarryRow_bounded) <;> omega

theorem upgradeGateCore_bounded (numRows : Nat) (chain : Bool) (flags : GateFlags) (n : Nat)
    (hn : 8 + 25 * numRows ≤ n) : BoundAll (upgradeGateCore numRows chain flags) n := by
  obtain ⟨f1, f2, f3⟩ := flags
  unfold upgradeGateCore
  rw [boundAll_append, boundAll_append, boundAll_append, boundAll_append, boundAll_flatMap]
  refine ⟨?_, boundAll_add (by omega) (by omega) (by omega), ?_, ?_, ?_⟩
  · cases f1
    · exact boundAll_nil n
    · show BoundAll (addNoOverflowRows 2 3 0) n
      exact boundAll_add (by omega) (by omega) (by omega)
  · exact (boundAll_cons _ _ _).2 ⟨boolRow_bounded (by omega), boundAll_nil n⟩
  · cases f3
    · exact boundAll_nil n
    · show BoundAll [pinOneRow 6] n
      exact (boundAll_cons _ _ _).2 ⟨pinOneRow_bounded (by omega), boundAll_nil n⟩
  · intro r hr
    have hr' : r < numRows := List.mem_range.1 hr
    have hbase : rowBase r + 25 ≤ n := by unfold rowBase; omega
    rw [boundAll_append, boundAll_append]
    refine ⟨?_, transitionRows_bounded _ _ _ hbase, ?_⟩
    · cases r with
      | zero =>
        have h0 : rowBase 0 = 8 := rfl
        rw [h0] at hbase
        show BoundAll [eqWordsRow 8 4, eqWordsRow 9 5, eqWordsRow 10 1] n
        exact (boundAll_cons _ _ _).2 ⟨eqWordsRow_bounded (by omega) (by omega),
          (boundAll_cons _ _ _).2 ⟨eqWordsRow_bounded (by omega) (by omega),
            (boundAll_cons _ _ _).2 ⟨eqWordsRow_bounded (by omega) (by omega), boundAll_nil n⟩⟩⟩
      | succ r =>
        have hprev : rowBase r + 25 = rowBase (r + 1) := by unfold rowBase; omega
        cases chain
        · exact boundAll_nil n
        · show BoundAll [eqWordsRow (rowBase (r + 1)) (rowBase r + 4),
            eqWordsRow (rowBase (r + 1) + 1) (rowBase r + 5),
            eqWordsRow (rowBase (r + 1) + 2) (rowBase r + 6)] n
          exact (boundAll_cons _ _ _).2 ⟨eqWordsRow_bounded (by omega) (by omega),
            (boundAll_cons _ _ _).2 ⟨eqWordsRow_bounded (by omega) (by omega),
              (boundAll_cons _ _ _).2 ⟨eqWordsRow_bounded (by omega) (by omega), boundAll_nil n⟩⟩⟩
    · unfold finalRows
      split
      · rw [boundAll_append]
        exact ⟨boundAll_add (by omega) (by omega) (by omega),
          (boundAll_cons _ _ _).2 ⟨eqWordsRow_bounded (by omega) (by omega), boundAll_nil n⟩⟩
      · exact boundAll_nil n

/-! ## The gate circuit -/

/-- First of the four salt words. -/
def saltBase (numRows : Nat) : Nat := 8 + 25 * numRows

/-- First word of the commitment gadget. -/
def commitBase (numRows : Nat) : Nat := 12 + 25 * numRows

/-- `"SYM_BISIM_UPG_V1"`. -/
def commitTag : List UInt8 :=
  [0x53, 0x59, 0x4D, 0x5F, 0x42, 0x49, 0x53, 0x49, 0x4D, 0x5F, 0x55, 0x50, 0x47, 0x5F, 0x56, 0x31]

def commitDomain : UInt8 := 0x1F

/-- `new_limit, init_hot, init_cold, exit_live`, then the salt. -/
def commitMsgWords (numRows : Nat) : List Nat :=
  [2, 4, 5, 6, saltBase numRows, saltBase numRows + 1, saltBase numRows + 2, saltBase numRows + 3]

/-- The 80-byte commitment preimage read off a trace. -/
def commitPreimage (numRows : Nat) (w : Nat → BitVec 64) : List UInt8 :=
  commitTag ++ ((commitMsgWords numRows).map w).flatMap le8

theorem commitPreimage_length (numRows : Nat) (w : Nat → BitVec 64) :
    (commitPreimage numRows w).length = 80 := by
  unfold commitPreimage
  rw [List.length_append, flatMap_le8_length, List.length_map]
  rfl

/-- Gate core, salt and commitment, with `floor_limit`, `init_old_bal` and the 7 commitment
words public. -/
def gateCircuitWith (numRows : Nat) (chain : Bool) (flags : GateFlags) : SlabCircuit where
  numWords := 12 + 25 * numRows + 326
  pubIoWords := [0, 1] ++ commitPubWords (commitBase numRows)
  andRows := upgradeGateCore numRows chain flags ++
    emitTurboShake12Commit (commitBase numRows) commitTag (commitMsgWords numRows) commitDomain

/-- The symbolic upgrade gate for `numRows` transition rows. -/
def upgradeGateCircuit (numRows : Nat) (chain : Bool) : SlabCircuit :=
  gateCircuitWith numRows chain GateFlags.strict

/-- **Soundness of the upgrade gate.** A satisfying trace meets `GateSpec`, and the public
statement is `floor_limit`, `init_old_bal` and the 50-byte one-block `TurboSHAKE256` digest of
`"SYM_BISIM_UPG_V1" ‖ new_limit ‖ init_hot ‖ init_cold ‖ exit_live ‖ salt`. -/
theorem upgradeGateCircuit_sound (numRows : Nat) (chain : Bool) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (h : (upgradeGateCircuit numRows chain).Sat pubIo w) :
    GateSpec numRows chain w ∧
      pubIo = [w 0, w 1] ++ turboShake256Block50 (commitPreimage numRows w) commitDomain := by
  obtain ⟨hio, hrows, _, _⟩ := (sat_iff_pubIo _ pubIo w).1 h
  have hsplit : SatAll (upgradeGateCore numRows chain GateFlags.strict) w ∧
      ∀ r ∈ emitTurboShake12Commit (commitBase numRows) commitTag (commitMsgWords numRows)
        commitDomain, r.Sat w := forall_mem_append'.1 hrows
  refine ⟨upgradeGateCore_sound hsplit.1, ?_⟩
  rw [hio]
  show ([0, 1] ++ commitPubWords (commitBase numRows)).map w = _
  rw [List.map_append, turboShake12Commit_sound _ _ _ _ w hsplit.2]
  rfl

theorem gateCircuitWith_wf (numRows : Nat) (chain : Bool) (flags : GateFlags) :
    (gateCircuitWith numRows chain flags).WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro idx hidx
    show idx < 12 + 25 * numRows + 326
    have hidx' : idx ∈ [0, 1] ++ commitPubWords (commitBase numRows) := hidx
    simp [commitPubWords, commitBase] at hidx'
    omega
  · show BoundAll (upgradeGateCore numRows chain flags ++
      emitTurboShake12Commit (commitBase numRows) commitTag (commitMsgWords numRows) commitDomain)
      (12 + 25 * numRows + 326)
    refine (boundAll_append _ _ _).2 ⟨upgradeGateCore_bounded _ _ _ _ (by omega),
      emitTurboShake12Commit_bounded (by unfold commitBase; omega) ?_⟩
    intro i hi
    simp [commitMsgWords, saltBase] at hi
    omega
  · intro r hr
    cases hr
  · intro t ht
    cases ht
  · intro rd hrd
    cases hrd

theorem upgradeGateCircuit_wf (numRows : Nat) (chain : Bool) :
    (upgradeGateCircuit numRows chain).WF :=
  gateCircuitWith_wf numRows chain GateFlags.strict

/-! ## Honest traces -/

/-- Extend a trace of the core and salt words with the honest commitment words. -/
def honestExtend (numRows : Nat) (core : Nat → BitVec 64) : Nat → BitVec 64 := fun i =>
  if i < commitBase numRows then core i
  else if i < commitBase numRows + 325 then
    keccakRounds ((i - commitBase numRows) / 25)
      (limbOfBytes (padBlockByte (commitPreimage numRows core) commitDomain))
      ((i - commitBase numRows) % 25)
  else if i = commitBase numRows + 325 then
    keccakRounds 12 (limbOfBytes (padBlockByte (commitPreimage numRows core) commitDomain)) 6 &&&
      0xFFFF#64
  else 0#64

theorem honestExtend_lt {numRows : Nat} {core : Nat → BitVec 64} {i : Nat}
    (h : i < commitBase numRows) : honestExtend numRows core i = core i := by
  unfold honestExtend
  rw [ite_eq_left h]

theorem honestExtend_state (numRows : Nat) (core : Nat → BitVec 64) (k i : Nat) (hk : k ≤ 12)
    (hi : i < 25) :
    honestExtend numRows core (commitBase numRows + 25 * k + i) =
      keccakRounds k (limbOfBytes (padBlockByte (commitPreimage numRows core) commitDomain)) i := by
  unfold honestExtend
  have h1 : ¬ commitBase numRows + 25 * k + i < commitBase numRows := by omega
  have h2 : commitBase numRows + 25 * k + i < commitBase numRows + 325 := by omega
  have e1 : (commitBase numRows + 25 * k + i - commitBase numRows) / 25 = k := by omega
  have e2 : (commitBase numRows + 25 * k + i - commitBase numRows) % 25 = i := by omega
  rw [ite_eq_right h1, ite_eq_left h2, e1, e2]

theorem honestExtend_preimage (numRows : Nat) (core : Nat → BitVec 64) :
    commitPreimage numRows (honestExtend numRows core) = commitPreimage numRows core := by
  have hs : saltBase numRows + 3 < commitBase numRows := by unfold saltBase commitBase; omega
  have hc : 12 ≤ commitBase numRows := by unfold commitBase; omega
  unfold commitPreimage commitMsgWords
  simp only [List.map_cons, List.map_nil]
  rw [honestExtend_lt (by omega : 2 < commitBase numRows),
    honestExtend_lt (by omega : 4 < commitBase numRows),
    honestExtend_lt (by omega : 5 < commitBase numRows),
    honestExtend_lt (by omega : 6 < commitBase numRows),
    honestExtend_lt (by omega : saltBase numRows < commitBase numRows),
    honestExtend_lt (by omega : saltBase numRows + 1 < commitBase numRows),
    honestExtend_lt (by omega : saltBase numRows + 2 < commitBase numRows),
    honestExtend_lt hs]

/-- The commitment rows hold on every honest extension. -/
theorem honestExtend_commit (numRows : Nat) (core : Nat → BitVec 64) :
    ∀ r ∈ emitTurboShake12Commit (commitBase numRows) commitTag (commitMsgWords numRows)
      commitDomain, r.Sat (honestExtend numRows core) := by
  rw [turboShake12Commit_sat_iff]
  have hpre := honestExtend_preimage numRows core
  unfold commitPreimage at hpre
  rw [hpre]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    have := honestExtend_state numRows core 0 j (by omega) hj
    rw [Nat.mul_zero, Nat.add_zero] at this
    rw [this]
    rfl
  · intro k hk i hi
    rw [honestExtend_state numRows core (k + 1) i (by omega) hi, keccakRounds_succ]
    exact keccakRoundBV_congr _
      (fun j hj => (honestExtend_state numRows core k j (by omega) hj).symm) i
  · have h306 := honestExtend_state numRows core 12 6 (by omega) (by omega)
    have e306 : commitBase numRows + 25 * 12 + 6 = commitBase numRows + 306 := by omega
    rw [e306] at h306
    rw [h306]
    unfold honestExtend
    have h1 : ¬ commitBase numRows + 325 < commitBase numRows := by omega
    have h2 : ¬ commitBase numRows + 325 < commitBase numRows + 325 := by omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl]

/-- Words of a trace given as a list, `0` beyond its end. -/
def wordsOf (l : List (BitVec 64)) : Nat → BitVec 64 := fun i => l.getD i 0#64

/-- Core and salt words of an honest one-row gate: a deposit of `5` into `(hot, cold) = (10, 20)`
under `new_limit = 50 ≤ floor_limit = 100`. -/
def honestDepositWords : List (BitVec 64) :=
  [100, 30, 50, 50, 10, 20, 1, 35,
   10, 20, 30, 5, 10, 25, 35, 1, 0, 0, 0, BitVec.allOnes 64, 0, 0, 0,
   5, 25, 35, 0, 50, 10, 30, 0, 20, 10,
   0x1111, 0x2222, 0x3333, 0x4444]

theorem honestDeposit_coreSem (flags : GateFlags) :
    CoreSem 1 true flags (honestExtend 1 (wordsOf honestDepositWords)) := by
  obtain ⟨f1, f2, f3⟩ := flags
  refine ⟨?_, by decide, by decide, ?_, ?_⟩
  · cases f1
    · exact trivial
    · show (_ : Nat) + _ = _
      decide
  · cases f3
    · exact trivial
    · show _ = 1#64
      decide
  · intro r hr
    obtain rfl : r = 0 := by omega
    refine ⟨by show _ ∧ _ ∧ _; decide, ?_, fun _ => by unfold FinalSem; decide⟩
    cases f2
    · show TransSem _ _ false
      unfold TransSem DepositSem
      decide
    · show TransSem _ _ true
      unfold TransSem DepositSem
      decide

/-- **The gate is satisfiable**: the honest one-row deposit trace satisfies it. -/
theorem upgradeGateCircuit_satisfiable :
    ∃ pubIo w, (upgradeGateCircuit 1 true).Sat pubIo w := by
  refine ⟨_, honestExtend 1 (wordsOf honestDepositWords), (sat_iff_pubIo _ _ _).2 ⟨rfl, ?_, ?_, ?_⟩⟩
  · show ∀ r ∈ upgradeGateCore 1 true GateFlags.strict ++
        emitTurboShake12Commit (commitBase 1) commitTag (commitMsgWords 1) commitDomain, r.Sat _
    exact forall_mem_append'.2
      ⟨(upgradeGateCore_sat 1 true GateFlags.strict _).2 (honestDeposit_coreSem _),
        honestExtend_commit 1 _⟩
  · intro r hr
    cases hr
  · intro rd hrd
    cases hrd

/-! ## Falsifiers: each relaxed fixture admits a trace the gate must refuse -/

def noLimitFloor : GateFlags := ⟨false, true, true⟩
def wrappingDeposit : GateFlags := ⟨true, false, true⟩
def noExitLiveness : GateFlags := ⟨true, true, false⟩

/-- A spend of `150` under `new_limit = 200` against `floor_limit = 100`. -/
def escalatingSpendWords : List (BitVec 64) :=
  [100, 400, 200, 0, 400, 0, 1, 250,
   400, 0, 400, 150, 250, 0, 250, 0, 1, 0, 0, 0, BitVec.allOnes 64, 0, 0,
   0, 0, 400, 150, 50, 250, 250, 0, 0, 400]

/-- A deposit of `2` into `cold = 2^64 - 1`, wrapping the balance down to `1`. -/
def wrappingDepositWords : List (BitVec 64) :=
  [100, BitVec.allOnes 64, 50, 50, 0, BitVec.allOnes 64, 1, 1,
   0, BitVec.allOnes 64, BitVec.allOnes 64, 2, 0, 1, 1, 1, 0, 0, 0, BitVec.allOnes 64, 0, 0, 0,
   2, 1, 1, 0, 50, 0, BitVec.allOnes 64, 0, BitVec.allOnes 64, 0]

/-- The honest deposit with `exit_live = 0`. -/
def deadExitWords : List (BitVec 64) :=
  [100, 30, 50, 50, 10, 20, 0, 35,
   10, 20, 30, 5, 10, 25, 35, 1, 0, 0, 0, BitVec.allOnes 64, 0, 0, 0,
   5, 25, 35, 0, 50, 10, 30, 0, 20, 10]

theorem relaxed_coreSem (flags : GateFlags) (l : List (BitVec 64))
    (hlimit : LimitSem (wordsOf l) flags.limitFloor)
    (hinit : ((wordsOf l) 4).toNat + ((wordsOf l) 5).toNat = ((wordsOf l) 1).toNat)
    (hbool : (wordsOf l) 6 &&& ~~~(1#64) = 0#64)
    (hpin : ExitPinSem (wordsOf l) flags.exitLiveness)
    (hlink : LinkSem (wordsOf l) 0 true)
    (htrans : TransSem (wordsOf l) 8 flags.depositNoOverflow)
    (hfinal : FinalSem (wordsOf l) 8) : CoreSem 1 true flags (wordsOf l) := by
  refine ⟨hlimit, hinit, hbool, hpin, ?_⟩
  intro r hr
  obtain rfl : r = 0 := by omega
  exact ⟨hlink, htrans, fun _ => hfinal⟩

/-- Without the limit-floor rows the core accepts a spend above `floor_limit`, which the old
vault refuses. -/
theorem falsifier_no_limit_floor :
    SatAll (upgradeGateCore 1 true noLimitFloor) (wordsOf escalatingSpendWords) ∧
      (wordsOf escalatingSpendWords 0).toNat < (wordsOf escalatingSpendWords 2).toNat ∧
      wordsOf escalatingSpendWords (rowBase 0 + 8) = 1#64 ∧
      (wordsOf escalatingSpendWords 0).toNat < (wordsOf escalatingSpendWords (rowBase 0 + 3)).toNat ∧
      ¬ GateSpec 1 true (wordsOf escalatingSpendWords) := by
  refine ⟨(upgradeGateCore_sat _ _ _ _).2 (relaxed_coreSem noLimitFloor _ trivial (by decide)
      (by decide) (by show _ = 1#64; decide) (by show _ ∧ _ ∧ _; decide)
      (by show TransSem _ 8 true; unfold TransSem DepositSem; decide)
      (by unfold FinalSem; decide)),
    by decide, by decide, by decide, ?_⟩
  intro hs
  exact absurd hs.limit_le (by decide)

/-- With wrapping deposit sums the core accepts a deposit that lowers the balance. -/
theorem falsifier_wrapping_deposit :
    SatAll (upgradeGateCore 1 true wrappingDeposit) (wordsOf wrappingDepositWords) ∧
      wordsOf wrappingDepositWords (rowBase 0 + 7) = 1#64 ∧
      (wordsOf wrappingDepositWords (rowBase 0 + 6)).toNat <
        (wordsOf wrappingDepositWords (rowBase 0 + 2)).toNat ∧
      ¬ GateSpec 1 true (wordsOf wrappingDepositWords) := by
  refine ⟨(upgradeGateCore_sat _ _ _ _).2 (relaxed_coreSem wrappingDeposit _
      (by show (_ : Nat) + _ = _; decide) (by decide)
      (by decide) (by show _ = 1#64; decide) (by show _ ∧ _ ∧ _; decide)
      (by show TransSem _ 8 false; unfold TransSem DepositSem; decide)
      (by unfold FinalSem; decide)),
    by decide, by decide, ?_⟩
  intro hs
  rcases (hs.rows 0 (by decide)).2.2 with h | h | h | h
  · exact absurd h.2.2.2.2.2.2 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)

/-- Without the exit-liveness pin the core accepts `exit_live = 0`. -/
theorem falsifier_no_exit_liveness :
    SatAll (upgradeGateCore 1 true noExitLiveness) (wordsOf deadExitWords) ∧
      wordsOf deadExitWords 6 = 0#64 ∧ ¬ GateSpec 1 true (wordsOf deadExitWords) := by
  refine ⟨(upgradeGateCore_sat _ _ _ _).2 (relaxed_coreSem noExitLiveness _
      (by show (_ : Nat) + _ = _; decide) (by decide)
      (by decide) trivial (by show _ ∧ _ ∧ _; decide)
      (by show TransSem _ 8 true; unfold TransSem DepositSem; decide)
      (by unfold FinalSem; decide)),
    by decide, ?_⟩
  intro hs
  exact absurd hs.exit_live (by decide)

/-! ## Emitted artifacts -/

/-- `(numRows, chain)` of the pinned gate circuits. -/
def pinnedGateShapes : List (Nat × Bool) :=
  [(1, true), (2, true), (4, true), (8, true), (2, false), (4, false)]

def gateArtifactName (numRows : Nat) (chain : Bool) : String :=
  s!"symbolic_upgrade_gate_r{numRows}_{if chain then "chained" else "unchained"}.slbc"

/-- The pinned gate circuits, by file name. -/
def slbcArtifacts : List (String × ByteArray) :=
  pinnedGateShapes.map fun (n, chain) =>
    (gateArtifactName n chain, encodeSlabCircuitSlbc (upgradeGateCircuit n chain))

/-- One-row relaxed circuits, for negative tests only. -/
def slbcTestArtifacts : List (String × ByteArray) :=
  [("symbolic_upgrade_gate_r1_no_limit_floor.slbc",
      encodeSlabCircuitSlbc (gateCircuitWith 1 true noLimitFloor)),
   ("symbolic_upgrade_gate_r1_wrapping_deposit.slbc",
      encodeSlabCircuitSlbc (gateCircuitWith 1 true wrappingDeposit)),
   ("symbolic_upgrade_gate_r1_no_exit_liveness.slbc",
      encodeSlabCircuitSlbc (gateCircuitWith 1 true noExitLiveness))]

end Dsig.Coalgebra.SymbolicBisimSlabEmit
