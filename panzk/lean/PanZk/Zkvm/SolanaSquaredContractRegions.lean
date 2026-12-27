-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredContract
import PanZk.Zkvm.SolanaSquaredClosingSound
import PanZk.Zkvm.ProofFission.Lane
import PanZk.ZkLean.RatchetFloorEnv
import PanZk.ZkLean.ZkLeanEntryBoundary
import PanZk.ZkLean.HolographicEnv

/-!
# What the regions of a contract's book establish

`SolanaSquaredContract.contractBook` is the kernel's book and six regions more. Here are the five that the entry calls:

* `Nm H Q d e`: the digest `d` is the hash that the kernel has of the closed term `e`, and the blocks of that hash were asked. Of terms made of constants and applications (`Flat`), which circuits are;
* `BitsC`, `IndexC`, `FinderC`: a lane returns the hash of the number, of the wire's number, and of the bits of an account;
* `MeasureC`: the hash carried is that of some gates (`gatesE`), and the rows of theirs were counted;
* `EvalC`: the hash carried is that of some gates, which the counts before and after and the private wires in the heap satisfy, and the rows that follow go on to the last count (`Rows`);
* `kernel_run`: a run of the book that begins in the kernel's root region is a run of the kernel's book.

Each speaks of a heap that has the interface's constants (`Dict`), which the entry checks.
-/

namespace PanZk.Zkvm.SolanaSquared.Contract

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.ZkLean (Expr Level)
open PanZk.ZkLean.SemVmBook (Block64 Hash256 Sponge64 exprHash exprSummaryWord exprTag isCtorNF hashPair domExprNode domLvlNode zkLeanSemBook lvlHash lvlListHash)
open PanZk.ZkLean.SemVmBookSound (exprHashBlocks ScopedSemSponge lvlHashBlocks lvlListHashBlocks)
open PanZk.ZkLean.KernelPrelude (k bitsE indexE)
open PanZk.ZkLean.RatchetFloorEnv (numE wireE gateE gatesE circuitE names iGatesNil iGatesCons iGateMul iGateAdd)
open PanZk.ZkLean.VaultFloor (bitsOf add_eq mul_eq)
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc wireVal gateSat gatesSat rowsSat)
open PanZk.ZkLean.ParetoRatchetFloor (gateRows perRow)

set_option autoImplicit false

/-! ## The hash of a term -/

/-- The kernel's block of two digests. -/
abbrev blk (a b : Dg) : Block64 := (a.a, a.b, a.c, a.d, b.a, b.b, b.c, b.d)
def dg (h : Hash256) : Dg := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
/-- The compression function of the ledger, from the sponge that the machine runs. -/
def comp (H : Sponge64) : Comp := fun a b => dg (H (blk a b))
def asked (Q : Block64 → Prop) : Asked := fun a b => Q (blk a b)

theorem isComp_scoped (H : Sponge64) (Q : Block64 → Prop) : IsComp (comp H) (asked Q) (ScopedSemSponge H Q) := by
  intro a b r h
  obtain ⟨q, e⟩ : Q (blk a b) ∧ (r.a, r.b, r.c, r.d) = H (blk a b) := h
  refine ⟨?_, q⟩
  unfold comp dg
  rw [← e]

/-- Constants without parameters in their universes, and applications. -/
def Flat : Expr → Bool
  | .const _ us => us.all fun l => l.params.isEmpty
  | .app f a => Flat f && Flat a
  | _ => false

theorem flat_facts : ∀ e, Flat e = true → e.hasFVar = false ∧ (e.levels.any fun l => !l.params.isEmpty) = false ∧ e.bvarRange = 0 ∧ isCtorNF .empty e = false
  | .const c us, h => by
    refine ⟨rfl, ?_, rfl, ?_⟩
    · rw [List.any_eq_false]
      intro l m
      have := List.all_eq_true.1 h l m
      simp [this]
    · cases us <;> rfl
  | .app f a, h => by
    simp only [Flat, Bool.and_eq_true] at h
    obtain ⟨f1, f2, f3, f4⟩ := flat_facts f h.1
    obtain ⟨a1, a2, a3, _⟩ := flat_facts a h.2
    refine ⟨by simp [Expr.hasFVar, f1, a1], ?_, by simp [Expr.bvarRange, f3, a3], by simp [isCtorNF, f4]⟩
    rw [Expr.levels, List.any_append, f2, a2]; rfl
  | .bvar _, h | .fvar _, h | .sort _, h | .lam _ _, h | .forallE _ _, h | .letE _ _ _, h | .lit _, h | .proj _ _ _, h => by simp [Flat] at h

theorem summary_flat {e : Expr} (h : Flat e = true) : exprSummaryWord .empty e = BitVec.ofNat 64 (exprTag e) := by
  obtain ⟨h1, h2, h3, h4⟩ := flat_facts e h
  simp only [exprSummaryWord, h1, h2, h3, h4]
  rfl

/-- The hash of a term. -/
def nm (H : Sponge64) (e : Expr) : Dg := dg (exprHash H .empty e)

/-- `d` is the hash of `e`, and the blocks of that hash were asked. -/
structure Nm (H : Sponge64) (Q : Block64 → Prop) (d : Dg) (e : Expr) : Prop where
  eq : d = nm H e
  asked : ∀ x ∈ exprHashBlocks H .empty e, Q x

section Terms
variable {H : Sponge64} {Q : Block64 → Prop}

theorem Nm.app {df da p : Dg} {f a : Expr} (ff : Flat f = true) (fa : Flat a = true) (hf : Nm H Q df f) (ha : Nm H Q da a) (q₁ : Q (blk df da))
    (hp : p = comp H df da) (q₂ : Q (blk ⟨domExprNode, 4#64, p.a, p.b⟩ ⟨p.c, p.d, 0#64, 0#64⟩)) :
    Nm H Q (comp H ⟨domExprNode, 4#64, p.a, p.b⟩ ⟨p.c, p.d, 0#64, 0#64⟩) (.app f a) := by
  obtain ⟨rfl, qf⟩ := hf
  obtain ⟨rfl, qa⟩ := ha
  subst hp
  have s : exprSummaryWord .empty (.app f a) = 4#64 := (summary_flat (by simp only [Flat, ff, fa, Bool.and_self])).trans rfl
  constructor
  · unfold nm
    rw [exprHash, s]
    rfl
  · intro x hx
    rw [exprHashBlocks, s] at hx
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | hx | hx
    · exact q₂
    · exact q₁
    · exact qf x hx
    · exact qa x hx

end Terms

/-! ## Flat terms -/

theorem flat_bits : ∀ b, Flat (bitsE b) = true
  | .nil => rfl
  | .b0 b => by simp only [bitsE, Flat, flat_bits b]; rfl
  | .b1 b => by simp only [bitsE, Flat, flat_bits b]; rfl
theorem flat_num (n : Nat) : Flat (numE n) = true := by simp only [numE, Flat, flat_bits]; rfl
theorem flat_index : ∀ n, Flat (indexE n) = true
  | 0 => rfl
  | n + 1 => by simp only [indexE, Flat, flat_index n]; rfl
theorem flat_wire : ∀ w, Flat (wireE w) = true
  | .inp | .out => rfl
  | .wit i => by simp only [wireE, Flat, flat_index]; rfl
  | .lit n => by simp only [wireE, Flat, flat_num]; rfl
theorem flat_gate : ∀ g, Flat (gateE g) = true
  | .mul a b c | .add a b c => by simp only [gateE, Flat, flat_wire]; rfl
theorem flat_gates : ∀ gs, Flat (gatesE gs) = true
  | .nil => rfl
  | .cons g gs => by simp only [gatesE, Flat, flat_gate, flat_gates gs]; rfl
theorem flat_circuit : ∀ d, Flat (circuitE d) = true
  | .mk rows gs => by simp only [circuitE, Flat, flat_num, flat_gates]; rfl
theorem flat_address : ∀ f, Flat (names.address f) = true
  | [] => rfl
  | b :: f => by simp only [PanZk.ZkLean.NamedGoal.Names.address, Flat, flat_address f]; cases b <;> rfl

theorem bits_step {n : Nat} (h : n ≠ 0) : bitsE (bitsOf n) = .app (if n % 2 = 1 then K.b1 else K.b0).constE (bitsE (bitsOf (n / 2))) := by
  rw [bitsOf]
  simp only [h, ↓reduceDIte]
  rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [e] <;> rfl

/-! ## The constants in the heap -/

/-- The heap has the interface's constants in their places. -/
def Dict (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) : Prop := ∀ c : K, Nm H Q (recAt mem (BitVec.ofNat 64 (dict + 2 * c.at))) c.term

theorem K.flat (c : K) : Flat c.term = true := by cases c <;> rfl

/-! ## Rules -/

section Rules
variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem isZeroW_bwp {a : W .u64} (h : a.id < n) : SemBWP mem sponge CallOk V g gVal n es (isZeroW a) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = maskOf (decide (V a.id = 0#64))) :=
  (SemBWP.of_semWP (wp_isZeroW h)).weaken fun _ _ _ _ ⟨a, b, _, d⟩ => ⟨Nat.le_of_lt a, b, d⟩

theorem requireLeW_bwp {a b : W .u64} (ha : a.id < n) (hb : b.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (requireLeW a b) (fun _ n' _ => n ≤ n' ∧ True ∧ (gVal = true → (V a.id).toNat ≤ (V b.id).toNat)) :=
  (SemBWP.of_semWP (wp_requireLeW ha hb)).weaken fun _ _ _ _ ⟨a, _, d⟩ => ⟨Nat.le_of_lt a, trivial, d⟩

theorem arg1W_bwp (h : 1 < n) : SemBWP mem sponge CallOk V g gVal n es (arg1W .u64) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = V 1) :=
  (SemBWP.of_semWP (wp_arg1W _ h)).weaken fun _ _ _ _ ⟨a, _, _, c, d⟩ => ⟨by omega, c, d⟩

theorem carryInW_bwp (i : Nat) (h : 2 + i < n) : SemBWP mem sponge CallOk V g gVal n es (carryInW i .u64) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = V (2 + i)) :=
  (SemBWP.of_semWP (wp_carryInW i _ h)).weaken fun _ _ _ _ ⟨a, _, _, c, d⟩ => ⟨by omega, c, d⟩

theorem product_words (x y : Word) : if ProofFission.Book.high x y = 0#64 then (ProofFission.Book.low x y).toNat = x.toNat * y.toNat else 2 ^ 64 ≤ x.toNat * y.toNat := by
  unfold ProofFission.Book.high ProofFission.Book.low
  have lt : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' x.isLt y.isLt
  generalize x.toNat * y.toNat = p at *
  split
  · rename_i z
    have z := congrArg BitVec.toNat z
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul lt)] at z
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_div_eq_zero (by decide) z)
  · rename_i z
    refine Nat.le_of_not_lt fun h => z ?_
    rw [Nat.div_eq_of_lt h]

theorem mulW_bwp {a b : W .u64} (ha : a.id < n) (hb : b.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (ProofFission.Book.mulW a b) (fun o n' _ => n ≤ n' ∧ (o.1.id < n' ∧ o.2.id < n') ∧
      if V o.2.id = 0#64 then (V o.1.id).toNat = (V a.id).toNat * (V b.id).toNat else 2 ^ 64 ≤ (V a.id).toNat * (V b.id).toNat) :=
  (SemBWP.of_semWP (ProofFission.Book.wp_mulW ha hb)).weaken fun _ _ _ _ ⟨a, b, c, d⟩ => ⟨Nat.le_of_lt a, b, by
    rw [c, d]; exact product_words _ _⟩

/-- A block under a condition: what it establishes when it runs, and where its words are. -/
theorem withG_bwp {α : Type} {c : W .mask} {body : SemM α} (B : α → Nat → Prop) (P : α → Prop) (hc : c.id < n)
    (hb : ∀ (g' : W .mask) (b : Bool) (n₀ : Nat) (es₀ : ESt), n < n₀ → (b = true → gVal = true ∧ (V c.id).getLsbD 0 = true) →
      SemBWP mem sponge CallOk V g' b n₀ es₀ body (fun o n' _ => n₀ ≤ n' ∧ B o n' ∧ (b = true → P o))) :
    SemBWP mem sponge CallOk V g gVal n es (withGuard c body) (fun o n' _ => n ≤ n' ∧ B o n' ∧ (gVal = true → (V c.id).getLsbD 0 = true → P o)) :=
  bwp_withGuard_tail hc fun g' n₀ es₀ l _ =>
    (hb g' _ n₀ es₀ l (by simp)).weaken fun _ _ _ _ ⟨a, b, c⟩ => ⟨by omega, b, fun t u => c (by simp [t, u])⟩

theorem bit_mask (b : Bool) : (maskOf b).getLsbD 0 = b := maskOf_getLsbD_zero b

theorem constV_bwp (c : K) : SemBWP mem sponge CallOk V g gVal n es (constK c) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
    (gVal = true → o.v V = recAt mem (BitVec.ofNat 64 (dict + 2 * c.at)))) := by
  unfold constK
  bstep p h
  refine (readD_bwp (by wlt)).weaken ?_
  intro o _ _ _ ⟨_, ho, e⟩
  exact ⟨by omega, ho, fun t => by rw [e t, h]⟩

theorem constK_bwp (c : K) : SemBWP mem sponge CallOk V g gVal n es (constK c) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
    (gVal = true → Dict H Q mem → Nm H Q (o.v V) c.term)) :=
  (constV_bwp c).weaken fun _ _ _ _ ⟨a, b, e⟩ => ⟨a, b, fun t d => by rw [e t]; exact d c⟩

/-- The bounds of every digest at hand, word by word. -/
macro "lts" : tactic => `(tactic| repeat (rename DW.Lt _ _ => hL; obtain ⟨_, _, _, _⟩ := hL))

theorem appM_bwp (hs : IsComp (comp H) (asked Q) sponge) {f a : DW} (hf : f.Lt n) (ha : a.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (appM f a) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (gVal = true → ∀ ef ea : Expr, Flat ef = true → Flat ea = true → Nm H Q (f.v V) ef → Nm H Q (a.v V) ea → Nm H Q (o.v V) (.app ef ea))) := by
  unfold appM
  bfrag hashD_bwp hs hf ha with p h1
  lts
  bstep dom h2
  bstep tag h3
  bstep zero h4
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro o _ _ _ ⟨_, ho, h⟩
  refine ⟨by omega, ho, fun t ef ea ff fa nf na => ?_⟩
  obtain ⟨e₁, q₁⟩ := h1 t
  obtain ⟨e₂, q₂⟩ := h t
  simp only [dwv, h2, h3, h4] at e₂ q₂
  rw [e₂]
  exact Nm.app (p := p.v V) ff fa nf na q₁ e₁ q₂

end Rules

/-! ## The contracts -/

/-- What the private wires of a row hold that begin at the cell `ws`. -/
def wits (mem : Heap) (ws : Word) (i : Nat) : Nat := (mem (ws + BitVec.ofNat 64 i)).1.toNat

/-- Rows one after another, from the count `i` to the count `o`, each of gates with the hash `d`. -/
inductive Rows (H : Sponge64) (Q : Block64 → Prop) (d : Dg) : Nat → Nat → Nat → Prop
  | done (i : Nat) : Rows H Q d 0 i i
  | row {n i m o : Nat} (gs : Gates) (w : Nat → Nat) (hash : Nm H Q d (gatesE gs)) (sat : gatesSat i m w gs) (rest : Rows H Q d n m o) : Rows H Q d (n + 1) i o

/-- The next account's bits. -/
def shr1 (x : Dg) : Dg := ⟨x.a >>> 1 ||| x.b <<< 63, x.b >>> 1 ||| x.c <<< 63, x.c >>> 1 ||| x.d <<< 63, x.d >>> 1⟩
/-- The first `n` bits of an account, the low one of its first word at the head. -/
def bitsAt : Nat → Dg → List Bool
  | 0, _ => []
  | n + 1, x => x.a.getLsbD 0 :: bitsAt n (shr1 x)

def BitsC (H : Sponge64) (Q : Block64 → Prop) : RegionContract := fun mem a0 _ _ ret => Dict H Q mem → Nm H Q (recAt mem ret) (bitsE (bitsOf a0.toNat))
def IndexC (H : Sponge64) (Q : Block64 → Prop) : RegionContract := fun mem a0 _ _ ret => Dict H Q mem → Nm H Q (recAt mem ret) (indexE a0.toNat)
def FinderC (H : Sponge64) (Q : Block64 → Prop) : RegionContract := fun mem a0 _ cs ret => Dict H Q mem → Nm H Q (recAt mem ret) (names.address (bitsAt a0.toNat (dgAt cs 0)))
def MeasureC (H : Sponge64) (Q : Block64 → Prop) : RegionContract := fun mem _ _ cs ret => Dict H Q mem → (cs.getD 4 0#64).toNat < lim →
  ∃ gs : Gates, Nm H Q (dgAt cs 0) (gatesE gs) ∧ ret.toNat = (cs.getD 4 0#64).toNat + perRow gateRows gs
def EvalC (H : Sponge64) (Q : Block64 → Prop) : RegionContract := fun mem _ _ cs _ => Dict H Q mem → cs.getD 12 0#64 ≠ 0#64 →
  ∃ gs : Gates, Nm H Q (dgAt cs 0) (gatesE gs) ∧ gatesSat (cs.getD 8 0#64).toNat (cs.getD 9 0#64).toNat (wits mem (cs.getD 10 0#64)) gs ∧
    Rows H Q (dgAt cs 4) ((cs.getD 12 0#64).toNat - 1) (cs.getD 9 0#64).toNat (cs.getD 13 0#64).toNat

def contracts (H : Sponge64) (Q : Block64 → Prop) : BookContracts contractBook := fun i =>
  if i = bitsId then BitsC H Q else if i = indexId then IndexC H Q else if i = measureId then MeasureC H Q else if i = evalId then EvalC H Q else if i = finderId then FinderC H Q
  else fun _ _ _ _ _ => True

/-- What is known of a call in a run: it derives, and it meets its region's contract. -/
def Known (H : Sponge64) (Q : Block64 → Prop) (sponge : SpongeRel) (mem : Heap) (c : SRec) : Prop := BookSem contractBook mem sponge c ∧ ContractCallOk (contracts H Q) mem c

section Calls
variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sponge : SpongeRel} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem known_at {i : Nat} (lt : i < 2 ^ 64) {c : SRec} (h : Known H Q sponge mem c) (hr : c.region = BitVec.ofNat 64 i) (hs : c.status = 0#64) :
    contracts H Q i mem c.arg0 c.arg1 c.carry c.ret := by
  have h := h.2 hs
  rwa [hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt] at h

theorem call_bwp (i : Nat) (lt : i < 2 ^ 64) {callee a0 a1 : W .u64} {carry : List (W .u64)} (e : V callee.id = BitVec.ofNat 64 i) (hk : callee.id < n) (h0 : a0.id < n) (h1 : a1.id < n)
    (hc : ∀ w ∈ carry, w.id < n) :
    SemBWP mem sponge (Known H Q sponge mem) V g gVal n es (callW callee a0 a1 carry) (fun r n' _ => n ≤ n' ∧ r.id < n' ∧
      (gVal = true → contracts H Q i mem (V a0.id) (V a1.id) (carry.map fun w => V w.id) (V r.id))) :=
  (bwp_callW hk h0 h1 hc).weaken fun _ _ _ _ ⟨a, b, c, _⟩ => ⟨Nat.le_of_lt a, b, fun t => known_at lt (c t) e rfl⟩

theorem next_bwp (i : Nat) (lt : i < 2 ^ 64) {callee a0 a1 : W .u64} {carry : List (W .u64)} (e : V callee.id = BitVec.ofNat 64 i) (hk : callee.id < n) (h0 : a0.id < n) (h1 : a1.id < n)
    (hc : ∀ w ∈ carry, w.id < n) :
    SemBWP mem sponge (Known H Q sponge mem) V g gVal n es (callNextW callee a0 a1 carry) (fun r n' _ => n ≤ n' ∧ r.id < n' ∧
      (gVal = true → contracts H Q i mem (V a0.id) (V a1.id) (carry.map fun w => V w.id) (V r.id))) :=
  (bwp_callNextW hk h0 h1 hc).weaken fun _ _ _ _ ⟨a, b, c, _⟩ => ⟨Nat.le_of_lt a, b, fun t => known_at lt (c t) e rfl⟩

/-- Every wire of a list. -/
macro "wall" : tactic => `(tactic| (lts; dsimp only [DW.wires, List.cons_append, List.nil_append]; repeat first
  | exact fun _ h => absurd h List.not_mem_nil
  | refine List.forall_mem_cons.2 ⟨by wlt, ?_⟩))

theorem mask_not (b : Bool) : ~~~maskOf b = maskOf (!b) := by cases b <;> decide

theorem half (x : Word) : (x >>> (1 : UInt8).toNat).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

theorem low_bit (x : Word) : x.getLsbD 0 = decide (x.toNat % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_zero]

/-! ## The hashes of numbers -/

theorem bits_bwp (hs : IsComp (comp H) (asked Q) sponge) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨2⟩ true 3 es bitsProg (fun o _ _ => BitsC H Q mem (V 0) (V 1) [] (V o.id)) := by
  unfold bitsProg
  bstep v h1
  bstep zero h2
  bstep self h3
  bstep more h4
  refine SemBWP.step (withG_bwp (fun o n' => o.id < n') (fun o => V v.id ≠ 0#64 → Dict H Q mem → Nm H Q (recAt mem (V o.id)) (bitsE (bitsOf (V v.id).toNat))) (by wlt) ?_) ?_
  · intro g' b n₀ es₀ _ _
    bstep h e1
    refine SemBWP.step (call_bwp bitsId (by decide) h3 (by wlt) (by wlt) (by wlt) (fun _ h => absurd h List.not_mem_nil)) ?_
    intro r _ _ _ ⟨_, _, e2⟩
    bfrag readD_bwp (by wlt) with t e3
    bstep odd e4
    bfrag constK_bwp (H := H) (Q := Q) .b1 with one e5
    bfrag constK_bwp (H := H) (Q := Q) .b0 with nought e6
    bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with f e7
    bfrag appM_bwp hs (by dlt) (by dlt) with x e8
    refine (allocD_bwp (by dlt)).weaken ?_
    intro o _ _ _ ⟨_, ho, e9⟩
    refine ⟨by omega, ho, fun tr nz d => ?_⟩
    have e2 : Nm H Q (recAt mem (V r.id)) (bitsE (bitsOf (V h.id).toNat)) := e2 tr d
    rw [e1, half, ← e3 tr] at e2
    rw [e9 tr, bits_step (fun z => nz (BitVec.eq_of_toNat_eq z))]
    refine e8 tr _ _ (by split <;> rfl) (flat_bits _) ?_ e2
    rw [e7, e4, bit_mask, low_bit]
    by_cases q : (V v.id).toNat % 2 = 1
    · simp only [q, decide_true, ↓reduceIte]; exact e5 tr d
    · simp only [q, decide_false, ↓reduceIte]; exact e6 tr d
  intro r _ _ _ ⟨_, _, hr⟩
  bstep last h5
  refine SemBWP.step (withG_bwp (fun o n' => o.id < n') (fun o => Dict H Q mem → Nm H Q (recAt mem (V o.id)) K.nil.term) (by wlt) ?_) ?_
  · intro g' b n₀ es₀ _ _
    bfrag constK_bwp (H := H) (Q := Q) .nil with x e1
    refine (allocD_bwp (by dlt)).weaken ?_
    intro o _ _ _ ⟨_, ho, e2⟩
    exact ⟨by omega, ho, fun tr d => by rw [e2 tr]; exact e1 tr d⟩
  intro e _ _ _ ⟨_, _, he⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, ho⟩ d
  rw [ho, h4, bit_mask]
  have he := he rfl
  rw [h5, h4, mask_not, bit_mask] at he
  have hr := hr rfl
  rw [h4, bit_mask] at hr
  rw [← h1.2]
  by_cases z : V v.id = 0#64
  · simp only [z, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at he ⊢
    have : bitsE (bitsOf (0#64 : Word).toNat) = K.nil.term := by rw [bitsOf]; rfl
    rw [this]; exact he trivial d
  · simp only [z, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hr ⊢
    exact hr trivial trivial d

theorem index_bwp (hs : IsComp (comp H) (asked Q) sponge) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨2⟩ true 3 es indexProg (fun o _ _ => IndexC H Q mem (V 0) (V 1) [] (V o.id)) := by
  unfold indexProg
  bstep v h1
  bstep zero h2
  bstep one h2'
  bstep self h3
  bstep more h4
  refine SemBWP.step (withG_bwp (fun o n' => o.id < n') (fun o => V v.id ≠ 0#64 → Dict H Q mem → Nm H Q (recAt mem (V o.id)) (indexE (V v.id).toNat)) (by wlt) ?_) ?_
  · intro g' b n₀ es₀ _ _
    bstep h e1
    refine SemBWP.step (call_bwp indexId (by decide) h3 (by wlt) (by wlt) (by wlt) (fun _ h => absurd h List.not_mem_nil)) ?_
    intro r _ _ _ ⟨_, _, e2⟩
    bfrag readD_bwp (by wlt) with t e3
    bfrag constK_bwp (H := H) (Q := Q) .succ with f e5
    bfrag appM_bwp hs (by dlt) (by dlt) with x e8
    refine (allocD_bwp (by dlt)).weaken ?_
    intro o _ _ _ ⟨_, ho, e9⟩
    refine ⟨by omega, ho, fun tr nz d => ?_⟩
    have e2 : Nm H Q (recAt mem (V r.id)) (indexE (V h.id).toNat) := e2 tr d
    have pos : (V v.id).toNat ≠ 0 := fun z => nz (BitVec.eq_of_toNat_eq z)
    have e : (V v.id).toNat = (V h.id).toNat + 1 := by
      have := (V v.id).isLt
      rw [e1, h2', BitVec.toNat_sub]; show _ = (2 ^ 64 - 1 + _) % 2 ^ 64 + 1; omega
    rw [← e3 tr] at e2
    rw [e9 tr, e]
    exact e8 tr _ _ (K.flat .succ) (flat_index _) (e5 tr d) e2
  intro r _ _ _ ⟨_, _, hr⟩
  bstep last h5
  refine SemBWP.step (withG_bwp (fun o n' => o.id < n') (fun o => Dict H Q mem → Nm H Q (recAt mem (V o.id)) K.zero.term) (by wlt) ?_) ?_
  · intro g' b n₀ es₀ _ _
    bfrag constK_bwp (H := H) (Q := Q) .zero with x e1
    refine (allocD_bwp (by dlt)).weaken ?_
    intro o _ _ _ ⟨_, ho, e2⟩
    exact ⟨by omega, ho, fun tr d => by rw [e2 tr]; exact e1 tr d⟩
  intro e _ _ _ ⟨_, _, he⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, ho⟩ d
  rw [ho, h4, bit_mask]
  have he := he rfl
  rw [h5, h4, mask_not, bit_mask] at he
  have hr := hr rfl
  rw [h4, bit_mask] at hr
  rw [← h1.2]
  by_cases z : V v.id = 0#64
  · simp only [z, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at he ⊢
    exact he trivial d
  · simp only [z, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hr ⊢
    exact hr trivial trivial d

theorem finder_bwp (hs : IsComp (comp H) (asked Q) sponge) {cs : List Word} (hv : ∀ i < 4, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨6⟩ true 7 es finderProg (fun o _ _ => FinderC H Q mem (V 0) (V 1) cs (V o.id)) := by
  have hx : (dwAt 2).v V = dgAt cs 0 := by
    simp only [DW.v, dwAt, dgAt]
    exact Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide))
  unfold finderProg
  bstep v h1
  bstep zero h2
  bstep one h2'
  bstep more h4
  refine SemBWP.step (withG_bwp (fun o n' => o.id < n') (fun o => V v.id ≠ 0#64 → Dict H Q mem → Nm H Q (recAt mem (V o.id)) (names.address (bitsAt (V v.id).toNat ((dwAt 2).v V)))) (by wlt) ?_) ?_
  · intro g' b n₀ es₀ _ _
    bstep a1 a1e
    bstep a2 a2e
    bstep a3 a3e
    bstep b1 b1e
    bstep b2 b2e
    bstep b3 b3e
    bstep c1 c1e
    bstep c2 c2e
    bstep c3 c3e
    bstep d1 d1e
    bstep self h3
    bstep h e1
    refine SemBWP.step (call_bwp finderId (by decide) h3 (by wlt) (by wlt) (by wlt) (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> wlt)) ?_
    intro r _ _ _ ⟨_, _, e2⟩
    bfrag readD_bwp (by wlt) with t e3
    bstep odd e4
    bfrag constK_bwp (H := H) (Q := Q) .b1 with yes e5
    bfrag constK_bwp (H := H) (Q := Q) .b0 with no e6
    bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with f e7
    bfrag appM_bwp hs (by dlt) (by dlt) with x e8
    refine (allocD_bwp (by dlt)).weaken ?_
    intro o _ _ _ ⟨_, ho, e9⟩
    refine ⟨by omega, ho, fun tr nz d => ?_⟩
    have e2 : Nm H Q (recAt mem (V r.id)) (names.address (bitsAt (V h.id).toNat ⟨V a3.id, V b3.id, V c3.id, V d1.id⟩)) := e2 tr d
    have sh : (⟨V a3.id, V b3.id, V c3.id, V d1.id⟩ : Dg) = shr1 ((dwAt 2).v V) := by
      rw [a3e, a1e, a2e, b3e, b1e, b2e, c3e, c1e, c2e, d1e]; rfl
    have pos : (V v.id).toNat ≠ 0 := fun z => nz (BitVec.eq_of_toNat_eq z)
    have e : (V v.id).toNat = (V h.id).toNat + 1 := by
      have := (V v.id).isLt
      rw [e1, h2', BitVec.toNat_sub]; show _ = (2 ^ 64 - 1 + _) % 2 ^ 64 + 1; omega
    rw [← e3 tr, sh] at e2
    rw [e9 tr, e]
    refine e8 tr (if ((dwAt 2).v V).a.getLsbD 0 then names.one else names.zero) _ (by split <;> rfl) (flat_address _) ?_ e2
    rw [e7, e4, bit_mask]
    show Nm H Q (if ((dwAt 2).v V).a.getLsbD 0 = true then _ else _) _
    split
    · exact e5 tr d
    · exact e6 tr d
  intro r _ _ _ ⟨_, _, hr⟩
  bstep last h5
  refine SemBWP.step (withG_bwp (fun o n' => o.id < n') (fun o => Dict H Q mem → Nm H Q (recAt mem (V o.id)) K.nil.term) (by wlt) ?_) ?_
  · intro g' b n₀ es₀ _ _
    bfrag constK_bwp (H := H) (Q := Q) .nil with x e1
    refine (allocD_bwp (by dlt)).weaken ?_
    intro o _ _ _ ⟨_, ho, e2⟩
    exact ⟨by omega, ho, fun tr d => by rw [e2 tr]; exact e1 tr d⟩
  intro e _ _ _ ⟨_, _, he⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, ho⟩ d
  rw [ho, h4, bit_mask]
  have he := he rfl
  rw [h5, h4, mask_not, bit_mask] at he
  have hr := hr rfl
  rw [h4, bit_mask] at hr
  rw [← h1.2, ← hx]
  by_cases z : V v.id = 0#64
  · simp only [z, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at he ⊢
    exact he trivial d
  · simp only [z, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hr ⊢
    exact hr trivial trivial d

theorem numM_bwp (hs : IsComp (comp H) (asked Q) sponge) {v : W .u64} (hv : v.id < n) :
    SemBWP mem sponge (Known H Q sponge mem) V g gVal n es (numM v) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (gVal = true → Dict H Q mem → Nm H Q (o.v V) (numE (V v.id).toNat))) := by
  unfold numM
  bstep zero h1
  bstep self h2
  bfrag constK_bwp (H := H) (Q := Q) .num with f h3
  refine SemBWP.step (call_bwp bitsId (by decide) h2 (by wlt) (by wlt) (by wlt) (fun _ h => absurd h List.not_mem_nil)) ?_
  intro r _ _ _ ⟨_, _, h4⟩
  bfrag readD_bwp (by wlt) with t h5
  refine (appM_bwp hs (by dlt) (by dlt)).weaken ?_
  intro o _ _ _ ⟨_, ho, h6⟩
  refine ⟨by omega, ho, fun tr d => h6 tr _ _ (K.flat .num) (flat_bits _) (h3 tr d) ?_⟩
  rw [h5 tr]; exact h4 tr d

end Calls

end PanZk.Zkvm.SolanaSquared.Contract
