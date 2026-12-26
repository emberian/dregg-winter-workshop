-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.RvsdgRewrite
import Dsig.Compiler.SlabRunArray
import Dsig.Tooth
import PanZk.ZkLean.AgileVerifierPending
import PanZk.ZkLean.AgileVerifierVault
import PanZk.ZkLean.AgileVerifierShards
import PanZk.ZkLean.DirectCircuit
import PanZk.ZkLean.KernelConsistencyBook
import PanZk.ZkLean.SkewRatchetBounty

/-!
# A change of representation with a bounded way out

Replay a checked region rewrite and a list of slab passes. Compare circuits at the public
words only. Recover the private words by the new schedule, starting with the packed inputs.
All budgets count abstract instructions. The verifier of the certificates, cryptographic
operations and memory allocation are outside the schedule.
-/
namespace PanZk.ZkLean.ReflectiveSkewRatchet

open Dsig.Piop Dsig.Compiler Dsig.Compiler.WordRvsdg Dsig.Compiler.WRegion
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall Dsig.Compiler.SlabSupercompile
open SkewRatchetBounty
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The two checkers may change the private wire count at both boundaries. -/
theorem replay_sound {tables : List (List Word64)} {pins : List Nat}
    {src dst : RvsdgRegion Word64} {eqc : EqSatCert Word64}
    {a b : SlabCircuit} {passes : List Pass} {out : Circuit}
    (ha : RvsdgSlab.ofRegion tables pins src = some a)
    (hb : RvsdgSlab.ofRegion tables pins dst = some b)
    (he : checkEqSatCert (wordEnv tables) src dst eqc = true)
    (flat : b.blocks = []) (hp : replay ⟨b, []⟩ passes = some out) :
    Same ⟨a, []⟩ out := by
  refine Same.trans (b := ⟨b, []⟩) ?_ (replay_same (c := ⟨b, []⟩) flat hp)
  have sem := (checkEqSatCert_sound (wordEnv tables) src dst eqc he).2.1
  have hn : src.numInputs = dst.numInputs := by
    simp only [checkEqSatCert, Bool.and_eq_true, decide_eq_true_eq] at he
    exact he.1.1.1
  intro pub
  simp only [Circuit.sat_base, RvsdgSlab.ofRegion_sat_iff ha, RvsdgSlab.ofRegion_sat_iff hb, sem, hn]

def lots : RvsdgRegion Word64 :=
  .mk 3 none [.simple (.mul (.input 0) (.input 2)), .simple (.mul (.input 1) (.input 2)),
    .simple (.add (.node 0) (.node 1))] [.node 2] none

def batch : RvsdgRegion Word64 :=
  .mk 3 none [.simple (.add (.input 0) (.input 1)), .simple (.mul (.node 0) (.input 2))] [.node 1] none

def factor : EqSatCert Word64 :=
  ⟨[[(.factorAddMul, .mul (.add (.slot 0) (.slot 1)) (.slot 2))]]⟩

theorem checked_factor : checkEqSatCert (wordEnv []) lots batch factor = true := by
  simp only [lots, batch, checkEqSatCert, checkRegionLinearity, checkNodesLinearity, checkNodeLinearity,
    checkSimpleOpLinearity, regionToSlotted, nodesToSlotted, nodeToSlotted, pure, bind, Option.bind, List.nil_append]
  decide +kernel

def pins : List Nat := [0, 1, 2]

open Dsig.Compiler.SlabGadgets

def sum (i j k : Nat) : SlabAndRow := Slab.sumRow (.word i) (.word j) (sl1 i) (sl1 j) false k
def prod (a b lo hi : Nat) : SlabMul64Row := ⟨.word a, .word b, .word lo, .word hi⟩

def separate : Kernel :=
  ⟨⟨{ numWords := 8, pubIoWords := [0,1,2,7], andRows := [sum 3 5 7],
      mulRows := [prod 0 2 3 4, prod 1 2 5 6] }, []⟩, 3, pins, [.mul 0, .mul 1, .sum 7 0]⟩

def optimize : List Pass :=
  [.factor (.word 2) (.word 0) (.word 1) 3 4 5 6 7 (prod 0 2 3 4) (prod 1 2 5 6) (sum 3 5 7) (sum 0 1 3),
   .subst []]

def combined : Kernel :=
  ⟨⟨{ numWords := 6, pubIoWords := [0,1,2,5], andRows := [sum 0 1 3],
      mulRows := [prod 2 3 5 4] }, []⟩, 3, pins, [.sum 3 0, .mul 0]⟩

theorem replayed : replay separate.circuit optimize = some combined.circuit := by rfl

theorem syntax_ok : checkSyntax flagshipWeights noFns ⟨2, 26⟩ separate combined 8 = true := by
  refine checkSyntax_iff.mpr ⟨by decide, by decide, by decide, rfl, by decide, by decide, ?_⟩
  exact direct_of_checkL (l := [5,4,3,0,1,2]) (by decide +kernel) (by decide) (by decide) (by decide)

def offer : ReifiedSkewCandidate separate combined :=
  ⟨8, replay_same (c := separate.circuit) rfl replayed, 1#400⟩

def cert : ReifiedSkewRatchetCert flagshipWeights noFns ⟨2, 26⟩ separate combined :=
  (admitReifiedSkewRatchet? flagshipWeights noFns ⟨2, 26⟩ offer).get
    ((admitReifiedSkewRatchet?_isSome_iff offer).mpr syntax_ok)

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP SemVmBook SemVmBookSound

/-- A successor node whose child pointer refers to itself cannot be a checked level row. -/
#tooth cyclic_level_refused : ∀ {H : Sponge64} {Q : Block64 → Prop}
    {op : BitVec 64 → BitVec 64 → Prop} {mem : Heap} {i : Nat} {d h : Hash256},
    d.1 &&& 0xFF#64 = 1#64 → (lo32 d.2.2.1).toNat = i → ¬ LvlRow H Q op mem i d h := by
  intro H Q op mem i d h htag loop row
  cases row <;> try omega
  all_goals simp_all

/-- A cheaper extensionally equivalent circuit can still be refused. -/
#tooth ransom_refused :
    ParetoRatchetFloor.Ratchets (.mk DirectCircuit.fourPays (DirectCircuit.lockedPay 15)) ∧
    DirectCircuit.direct (DirectCircuit.lockedPay 15) = false :=
  ⟨DirectCircuit.locked_ratchets (x := 1) (y := 3) rfl, DirectCircuit.locked_not_direct _⟩

open ClosureNbeAndPropErasure

/-- Two quantities and their common price. The wire statement is still four words.
Only the persistent state is packed. -/
structure Quote where
  a : Fin 64
  b : Fin 64
  price : Fin 64

def pack (q : Quote) : Word64 := pack10x6 q.a q.b q.price 0 0 0 0 0 0 0
def lanes : List Nat := [0, 1, 2]
def unpack (x : Word64) : List Word64 := lanes.map fun i => BitVec.ofNat 64 (lane6 x i)
def word (x : Nat) := BitVec.ofNat 64 x
def inputs (q : Quote) := [word q.a, word q.b, word q.price]
def amount (q : Quote) : Nat := q.a.val * q.price.val + q.b.val * q.price.val
def statement (q : Quote) := inputs q ++ [word (amount q)]

theorem unpack_pack (q : Quote) : unpack (pack q) = inputs q := by
  have h := pack10x6_extract q.a q.b q.price 0 0 0 0 0 0 0 q.a.isLt q.b.isLt q.price.isLt
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [unpack, pack, lanes, List.map_cons, List.map_nil, h.1, h.2.1, h.2.2.1]
  rfl

/-- The equality follows from the submitted chain, for all word inputs, including overflow. -/
theorem factor_words (a b p : Word64) : (a + b) * p = a * p + b * p := by
  have h := (checkEqSatCert_sound (wordEnv []) lots batch factor checked_factor).2.1 [a,b,p] []
  simp only [lots, batch, evalRegion, evalNodes, evalNode, evalSimpleOp, evalPortRef, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, Prod.mk.injEq, List.cons.injEq, and_true] at h
  exact h

private theorem small (x : Fin 64) : (word x).toNat = x := by
  exact Nat.mod_eq_of_lt (by omega)

private theorem bound (x p : Fin 64) : x.val * p.val ≤ 63 * 63 :=
  Nat.mul_le_mul (by omega) (by omega)

/-- No accidental transfer of an equality modulo 2^64 to an unbounded treasury. -/
theorem factor_nat (q : Quote) : (q.a.val + q.b.val) * q.price.val = amount q := by
  have h := congrArg BitVec.toNat (factor_words (word q.a) (word q.b) (word q.price))
  have ha := bound q.a q.price
  have hb := bound q.b q.price
  have hc : (q.a.val + q.b.val) * q.price.val ≤ 126 * 63 := Nat.mul_le_mul (by omega) (by omega)
  simp only [BitVec.toNat_mul, BitVec.toNat_add, small] at h
  rw [Nat.mod_eq_of_lt (show q.a.val + q.b.val < 2^64 by omega),
      Nat.mod_eq_of_lt (show (q.a.val + q.b.val) * q.price.val < 2^64 by omega),
      Nat.mod_eq_of_lt (show q.a.val * q.price.val < 2^64 by omega),
      Nat.mod_eq_of_lt (show q.b.val * q.price.val < 2^64 by omega),
      Nat.mod_eq_of_lt (show q.a.val * q.price.val + q.b.val * q.price.val < 2^64 by omega)] at h
  exact h

/-- The migrator has one pack instruction, a fixed list of extracts, then the direct word program. -/
def realize (x : Word64) : Nat → Word64 :=
  let w := combined.circuit.runArray noFns combined.order (unpack x)
  fun i => w.getD i 0#64

def realizeSteps : Nat := 1 + lanes.length + combined.steps

private def values (q : Quote) : Nat → Word64
  | 0 => word q.a
  | 1 => word q.b
  | 2 => word q.price
  | 3 => word q.a + word q.b
  | 5 => word (amount q)
  | _ => 0#64

private theorem valid (q : Quote) {w : Nat → Word64} (eq : ∀ i, i < 6 → w i = values q i) :
    combined.circuit.Sat (statement q) w := by
  have ha := bound q.a q.price
  have hb := bound q.b q.price
  have hsum : (sum 0 1 3).Sat w := by
    rw [adds_sat (x := .word 0) (y := .word 1) (k := false) (z := 3) (by decide +kernel),
      eval_word, eval_word, eq 0 (by decide), eq 1 (by decide), eq 3 (by decide)]
    exact (BitVec.add_zero _).symm
  have hmul : (prod 2 3 5 4).Sat w := by
    rw [mulIs_sat (C := .word 3) (a := .word 2) (lo := 5) (hi := 4) (by decide +kernel),
      eval_word, eval_word, eq 3 (by decide), eq 2 (by decide), eq 5 (by decide), eq 4 (by decide)]
    change (word q.a + word q.b).toNat * (word q.price).toNat = (word (amount q)).toNat + 2^64 * (0#64).toNat
    rw [BitVec.toNat_add, small, small, small, Nat.mod_eq_of_lt (by omega), factor_nat]
    have hm : amount q < 2^64 := by unfold amount; omega
    simp [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
  rw [Circuit.Sat, sat_iff_pubIo]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · change statement q = [w 0,w 1,w 2,w 5]
    rw [eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 5 (by decide)]
    rfl
  · exact fun r hr => (List.mem_singleton.mp (show r ∈ [sum 0 1 3] from hr)) ▸ hsum
  · exact fun r hr => (List.mem_singleton.mp (show r ∈ [prod 2 3 5 4] from hr)) ▸ hmul
  · exact fun _ h => nomatch h
  · exact fun _ h => nomatch h

/-- The old public statement has a witness. The new one is the actual array run from a single word. -/
theorem realize_sat (q : Quote) :
    (∃ w, separate.circuit.Sat (statement q) w) ∧ combined.circuit.Sat (statement q) (realize (pack q)) := by
  have hw : combined.circuit.Sat (statement q) (values q) := valid q fun _ _ => rfl
  have h0 : combined.Given (statement q) (fun i => (inputs q).getD i 0#64) := by
    rintro (_ | _ | _ | j) _ _ hj
    · rfl
    · rfl
    · rfl
    · exact absurd hj (by change ¬ j + 3 < 3; omega)
  refine ⟨(offer.same _).mpr ⟨_, hw⟩, valid q ?_⟩
  unfold realize
  rw [unpack_pack]
  intro i hi
  exact (congrFun (combined.circuit.runArray_eq noFns combined.order (inputs q)) i).trans
    (owner_runs (by intro _ _ _ _ h; simp [noFns] at h) cert.ratchets.1.direct hw h0 i hi)

open VkRefinement (CircuitDesc CircuitSat)
open VaultFloor (VaultAdmits add_eq mul_eq)
open ParetoRatchetFloor (Ratchets Accepts admits_iff ratchets_iff)
open AgileVerifier (Admits ofCircuit treasury)

/-- One row with two private products, a sum, and a release to the running total. -/
def before (q : Quote) : CircuitDesc :=
  .mk 1 (.cons (.mul (.lit q.a) (.lit q.price) (.wit 0))
        (.cons (.mul (.lit q.b) (.lit q.price) (.wit 1))
        (.cons (.add (.wit 0) (.wit 1) (.wit 2))
        (.cons (.add .inp (.wit 2) .out) .nil))))

def after (q : Quote) : CircuitDesc :=
  .mk 1 (.cons (.add (.lit q.a) (.lit q.b) (.wit 0))
        (.cons (.mul (.wit 0) (.lit q.price) (.wit 1))
        (.cons (.add .inp (.wit 1) .out) .nil)))

private theorem before_iff (q : Quote) (i o : Nat) : Accepts (before q) i o ↔ i + amount q = o := by
  simp only [Accepts, before, VkRefinement.CircuitSat, VkRefinement.rowsSat, VkRefinement.gatesSat,
    VkRefinement.gateSat, VkRefinement.wireVal, add_eq, mul_eq, and_true, amount]
  constructor
  · rintro ⟨w, m, rfl, a, b, c, d⟩
    rw [a, b, c, d]
  · intro h
    exact ⟨fun _ j => if j = 0 then q.a.val * q.price.val else if j = 1 then q.b.val * q.price.val else amount q,
      i, rfl, rfl, rfl, rfl, h⟩

/-- Read the sum and low product out of the computed slab, in the positions of the new private wires. -/
def wires (x : Word64) : Nat → Nat → Nat :=
  let w := realize x
  fun _ j => (w (if j = 0 then 3 else 5)).toNat

theorem pays (q : Quote) (i : Nat) : CircuitSat (after q) i (i + amount q) (wires (pack q)) := by
  have hw := (realize_sat q).2
  have pub := ((sat_iff_pubIo _ _ _).mp hw.1).1
  let w := realize (pack q)
  change [word q.a, word q.b, word q.price, word (amount q)] = [w 0, w 1, w 2, w 5] at pub
  simp only [List.cons.injEq, and_true] at pub
  have sumEq := (adds_sat (r := sum 0 1 3) (x := .word 0) (y := .word 1) (k := false) (z := 3)
    (by decide +kernel) w).mp (hw.1.2.2.1 _ (by exact List.mem_singleton_self _))
  rw [eval_word, eval_word, ← pub.1, ← pub.2.1, show Slab.bit false = 0#64 from rfl, BitVec.add_zero] at sumEq
  have hm : amount q < 2^64 := by
    have := bound q.a q.price
    have := bound q.b q.price
    unfold amount; omega
  have h3 : (w 3).toNat = q.a.val + q.b.val := by rw [sumEq, BitVec.toNat_add, small, small, Nat.mod_eq_of_lt (by omega)]
  have h5 : (w 5).toNat = amount q := by rw [← pub.2.2.2, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
  refine ⟨i, rfl, ?_, ?_, ?_, trivial⟩
  · exact (add_eq _ _).trans h3.symm
  · change VkRefinement.mul (w 3).toNat q.price = (w 5).toNat
    rw [mul_eq, h3, factor_nat, h5]
  · change VkRefinement.add i (w 5).toNat = i + amount q
    rw [add_eq, h5]

theorem ratchets (q : Quote) : Ratchets (.mk (before q) (after q)) := by
  refine ratchets_iff.mpr ⟨fun i o => ?_, Nat.lt_succ_self 5, show 3 ≤ 4 by decide, show 4 ≤ 6 by decide⟩
  rw [before_iff]
  constructor
  · rintro rfl
    exact ⟨_, pays q i⟩
  · rintro ⟨w, m, rfl, ha, hp, ho, _⟩
    change VkRefinement.add q.a q.b = w 0 0 at ha
    change VkRefinement.mul (w 0 0) q.price = w 0 1 at hp
    change VkRefinement.add i (w 0 1) = o at ho
    rw [add_eq] at ha ho
    rw [mul_eq, ← ha, factor_nat] at hp
    rw [hp, ho]

/-- The public floor requires a strictly positive release even at count zero. -/
theorem admitted (q : Quote) (pos : 0 < amount q) : VaultAdmits (.mk (.mk 1 (amount q)) (after q)) := by
  have h : VaultAdmits (.mk (.mk 1 (amount q)) (before q)) := by
    refine (admits_iff _ _).mpr ⟨fun i o accept => VaultFloor.allows_iff.mpr ?_, fun i => ?_⟩
    · rw [← (before_iff q i o).mp accept, Nat.one_mul]
      exact ⟨Nat.le_add_right _ _, Nat.le_refl _⟩
    · refine ⟨amount q - 1, (before_iff q _ _).mpr ?_⟩
      rw [add_eq]; omega
  exact (ParetoRatchetFloor.ratchet_chain_preserves_floor_and_drops_cost h (.step (.refl _) (ratchets q))).1

open ReflectiveTacticBooks

/-- The only way a budget can be too small is a duration x at most the fixed path
length and strictly greater than the advertised budget. The multipliers are (1,1). -/
def overrun (budget : Nat) : LinSystem :=
  [⟨[1], realizeSteps⟩, ⟨[-1], -((budget : Int) + 1)⟩]

theorem six : LinSystem.Unsat (overrun 6) :=
  farkas_unsat_sound 1 _ [1,1] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem metered {budget : Nat} (h : LinSystem.Unsat (overrun budget)) : realizeSteps ≤ budget := by
  apply Nat.le_of_not_lt
  intro bad
  apply h (fun _ => (realizeSteps : Int))
  intro row hr
  simp [overrun] at hr
  rcases hr with rfl | rfl <;> simp [LinIneq.Sat, dotInt, List.range_succ] <;> omega

/-- Two distinct cost measures. The treasury counts rows, gates and reads. The word program
has an additional static bound on the definitions the owner executes. -/
theorem upgrade_sound (q : Quote) (pos : 0 < amount q) {budget : Nat} (checked : LinSystem.Unsat (overrun budget)) :
    Ratchets (.mk (before q) (after q)) ∧
    VaultAdmits (.mk (.mk 1 (amount q)) (after q)) ∧
    Admits (treasury (amount q)) (ofCircuit (after q)) ∧
    SkewParetoRatchet flagshipWeights noFns separate combined 8 ∧
    realizeSteps ≤ budget ∧
    ∀ i, CircuitSat (after q) i (i + amount q) (wires (pack q)) := by
  have h := admitted q pos
  have ha := AgileVerifier.vault_admits_agile 1 (amount q) _ h
  rw [Nat.one_mul] at ha
  have accepted := cert.ratchets.1
  have drop : cert.cand.drop = 8 := by
    have ok : checkSyntax flagshipWeights noFns ⟨2, 26⟩ separate combined offer.drop = true := syntax_ok
    simp only [cert, admitReifiedSkewRatchet?, dite_eq_left ok, Option.get_some]
    rfl
  rw [drop] at accepted
  exact ⟨ratchets q, h, ha, accepted, metered checked, pays q⟩

/-- Bind the system to the entry of R5, including its column index, arity and exact budget. -/
theorem book_budget {mem : Heap} {sponge : List Word64 → Prop} {r : SRec} {budget : Nat}
    (run : BookSem reflectiveTacticsSemBook mem sponge r)
    (entry : r.region = 5#64) (ok : r.status = 0#64) (col : r.arg0 = 0#64)
    (data : LinSysAt mem r.arg1 1 2 (overrun budget)) :
    LinSystem.Unsat (overrun budget) :=
  farkasLiaBook_sound run entry ok col data

#tooth underfunded : ¬ LinSystem.Unsat (overrun 5) :=
  fun h => absurd (metered h) (by decide)

#assert_std_axioms small bound valid before_iff
#assert_std_axioms replay_sound checked_factor replayed syntax_ok unpack_pack factor_words factor_nat
  realize_sat pays ratchets admitted six metered upgrade_sound book_budget cyclic_level_refused ransom_refused underfunded


/-! ## The three terminal statements of the two-asset wallet

This deployment packs a pair under a hash and permutes the three words. It does not
restrict balances to six bits. Its state, next-state and witness translators are literal
tape reads. The separate authorizing signature remains an input, on tape four.
-/

open AgileVerifier AgileVerifierEnv AgileVerifierShards KernelConsistencyBook
open NextSizeUpgrade (Shard Linked)

/-- A constant-index copy program, evaluated on tapes that the holder already has. -/
abbrev Copies := List (Nat × Nat)

def copy (tp : Nat → Nat → Nat) (ops : Copies) : Nat → Nat :=
  let tape := ops.map fun op => tp op.1 op.2
  fun i => tape.getD i 0

def stateCopies : Copies := [(0,2), (0,0), (0,1)]
def nextCopies : Copies := [(5,5), (5,3), (5,4)]
def witnessCopies : Copies := [(0,0), (0,1), (0,2), (5,3), (5,4), (5,5), (4,4), (4,5)]

def walletSteps := stateCopies.length + nextCopies.length + witnessCopies.length

/-- Materializing the three output tapes takes fourteen copies in total. -/
theorem wallet_copies (I : Interp) (tp : Nat → Nat → Nat) :
    copy tp stateCopies = tab I.H I.alu I.sg I.ex tp chainToTree.to zeros ∧
    copy tp nextCopies = tab I.H I.alu I.sg I.ex tp chainToTree.nxt zeros ∧
    copy tp witnessCopies = tab I.H I.alu I.sg I.ex tp chainToTree.wit zeros ∧ walletSteps = 14 := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · funext i; rcases i with _ | _ | _ | i <;> rfl
  · funext i; rcases i with _ | _ | _ | i <;> rfl
  · funext i; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl

/-- The three fields correspond to the admission, equivalence and migration certificates.
Their dependency lists are linked in topological order. -/
structure WalletBundle (H : Sponge64) where
  shards : List Shard
  linked : Linked [] shards
  runs : ∀ s ∈ shards, AcceptedRun H AgileVerifierEnv.env s.stmt
  admission : ∃ s ∈ shards, s.goal = goalE wallet.ports wallet.exit wallet.permitted treeImpl.code
    treeImpl.vk treeImpl.rounds treeImpl.bound treeImpl.com treeImpl.view treeImpl.inv treeImpl.labels
  equiv : ∃ s ∈ shards, s.goal = goalParetoE wallet.ports directImpl.code directImpl.vk directImpl.com
    directImpl.view directImpl.inv treeImpl.code treeImpl.vk treeImpl.com treeImpl.view treeImpl.inv
    chainToTree.to chainToTree.nxt chainToTree.wit chainToTree.back chainToTree.nxt' chainToTree.wit'
  migration : ∃ s ∈ shards, s.goal = goalMigratesE toTree.code toTree.vk toTree.rounds toTree.bound
    directImpl.com directImpl.view directImpl.inv treeImpl.com treeImpl.view treeImpl.inv

/-- For closed implication shards. A port-bearing Rust certificate needs its own
trace-to-shard linkage. No global injectivity of the compression function is assumed. -/
theorem wallet_defer {H : Sponge64} (bundle : WalletBundle H) (I : Interp) :
    (∃ s, ∃ hs : s ∈ bundle.shards, (bundle.runs s hs).Event) ∨
    (∀ r, Run' I wallet ⟨directImpl, directImpl, r⟩ [] ⟨treeImpl, directImpl, r⟩) ∧
      Equivalent wallet directImpl treeImpl chainToTree ∧ walletSteps = 14 := by
  by_cases bad : ∃ s, ∃ hs : s ∈ bundle.shards, (bundle.runs s hs).Event
  · exact .inl bad
  have proved : ∀ s ∈ bundle.shards, LowProved AgileVerifierEnv.env s.stmt :=
    fun s hs => (bundle.runs s hs).typed.resolve_left fun e => bad ⟨s, hs, e⟩
  obtain ⟨_, ha, a⟩ := bundle.admission
  obtain ⟨_, he, e⟩ := bundle.equiv
  obtain ⟨_, hm, m⟩ := bundle.migration
  have same : Equivalent wallet directImpl treeImpl chainToTree :=
    agileShards_pareto_true bundle.linked proved he e
  have adm : Admits wallet treeImpl := agileShards_admits_true bundle.linked proved ha a
  have move : Carries toTree directImpl treeImpl := agileShards_migrates_true bundle.linked proved hm m
  exact .inr ⟨defer_any_root (I := I) (mg := toTree) (t := chainToTree) adm same rfl rfl move, same, rfl⟩

#assert_std_axioms wallet_copies wallet_defer

open PendingMigration in
/-- The inbox and the full withdrawal can be in the same step. The three copy programs
materialize the intermediate state, the empty final state and the actual message accepted
by the tree. The holder provides two signature words, with no input from the finder. -/
theorem sweep_exit (I : Interp) (blind : Nat → Nat → Nat)
    (a b u v k ctx fresh : Nat) (prior : Option Nat) (r s : Nat) :
    let mid := I.H (I.H a b) k
    let post := I.H (I.H 0 0) k
    let inn := pair u v
    let out := pair (a + u) (b + v)
    let d := dig I.H wallet.ports (I.H fresh ctx) mid post inn out
    let w : Opening := ⟨a, b, 0, 0, prior, fresh⟩
    let tp := seen (w.before k) 0 0 ctx inn out
      (push 0 (push 0 (push 0 (push 0 (pair r s)))))
      (push a (push b (push k (push 0 (push 0 (push k zeros))))))
    I.sg k d r s = 1 →
      Accepted I blind ⟨wrap blind prior (I.H a (I.H b (I.H k 0))), blind fresh post, k, ctx, inn, out, d⟩ ∧
      copy tp stateCopies = push k (pair a b) ∧ copy tp nextCopies = w.after k ∧
      Took I treeImpl.code treeImpl.vk 0 (head mid post (I.H fresh ctx)) inn out
        (fun _ => copy tp witnessCopies) zeros ∧ walletSteps ≤ 14 := by
  intro mid post inn out d w tp signed
  have ha : VkRefinement.add a u = VkRefinement.add 0 (a + u) := by rw [add_eq, add_eq, Nat.zero_add]
  have hb : VkRefinement.add b v = VkRefinement.add 0 (b + v) := by rw [add_eq, add_eq, Nat.zero_add]
  refine ⟨⟨⟨w, rfl, rfl, rfl, ha, hb⟩, r, s, signed⟩, ?_, ?_, ?_, by decide⟩
  · funext i; rcases i with _ | _ | _ | i <;> rfl
  · funext i; rcases i with _ | _ | _ | i <;> rfl
  · exact ⟨⟨rfl, rfl⟩, ⟨ha, hb⟩, fun _ _ yes => yes signed⟩

#assert_std_axioms sweep_exit

end PanZk.ZkLean.ReflectiveSkewRatchet
