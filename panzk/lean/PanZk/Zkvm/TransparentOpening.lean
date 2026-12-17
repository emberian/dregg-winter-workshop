import PanZk.Zkvm.TransparentRun
import PanZk.Zkvm.SemVmQueryPhase
import PanZk.Zkvm.BinExtVole

/-! # The transparent child's `BinPcs` opening, inside the parent's book

After the claim batch the child's verifier calls `pcs::verify_bound` on the
same transcript (`dsig_slab::SlabVerifier::finish`): an opening of one claim on
the committed table, resuming the duplex from its aligned state. The parent
runs that opening as the bound `BinPcs` verifier program of
`SemVmQueryPhase` (`vpBook` of `txPlan r (.bound .merged) 1`), built with its
region ids starting where the parent's own regions end (`openingBook r desc o`)
and reading its arena, which the prover lays out from the child's opening
proof, from heap cell `0`, as the standalone program does. Its regions are
ordinary regions of the parent's book: no address or region id of them is
rewritten.

Three things the opening program reads from its own arena are what the rest
of the parent's book established, and the book checks each of them
(`bindProg`, one verifier step on four streams: the absorbed words, the drawn
words, the exports and the opening's arena):

* its start state (25 words at cell `spCell`) is the 25 words of the drawn
  stream after the drawn words, which the replay chain's hand-off
  (`TransparentReplay.finishSrc`) requires to be the duplex state after the
  calls before the opening;
* its commitment root (6 words at cell `boundRootCell`) is the root the
  child's header absorbed (words `290 .. 295` of the absorbed stream for the
  q22 leaf, read from `shape.txt`);
* its claim (a point of `committedVars` coordinates and a value at cell
  `boundClaimsCell`) is the claim the closing step exported, the last
  `5 (committedVars + 1)` words of its part of the exports stream.

`bind_accepts` states what an accepting run of `bindProg` gives: those words
are equal.

The opening's parameters are the child's: `openingRow` takes the plan-table
row of the descriptor's width at `qrom128` with the descriptor's number of
queries (a `Qrom148` row reuses the `Qrom128` row's folds), and the emitter
requires the row's descriptor words, with the descriptor's target tag, to be
the descriptor the child's header absorbs. The statement digest the program
checks binds the descriptor words themselves (`paramsWordsOf`). -/

namespace PanZk.Zkvm.TransparentOpening

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmTranscript PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.BinField
open Dsig.Piop (CommRingOps LawfulCommRing)

set_option autoImplicit false

/-! ## The opening's program -/

/-- The four words of the `BinPcsParams` digest of the descriptor words `desc`
(`SemVmQueryPhase.paramsDigest`, on the words themselves). -/
def paramsWordsOf (desc : List Nat) : List (BitVec 64) :=
  let digest := Dsig.Emit.turboShake256List (desc.flatMap Dsig.Spine.BinPcsVerify.le64) paramsDomain 32
  (Dsig.Spine.BinPcsVerify.chunks 8 digest).map fun c => BitVec.ofNat 64 (Dsig.Spine.BinPcsVerify.leNat c)

/-- The plan-table row of a child's opening descriptor
`[version, bitVars, logInvRate, queries, target, powBits, finalVars, encoding, 2^d0, stages, folds..]`:
the `qrom128` row of its width with its number of queries, when that row's
descriptor (merged encoding), with the descriptor's target tag, is `desc`. -/
def openingRow (desc : List Nat) : Option Row := do
  let base ← shippedRow (desc.getD 1 0) .qrom128
  let r := { base with queries := desc.getD 3 0 }
  if (descriptorWordsEnc r .merged).set 4 (desc.getD 4 0) == desc then some r else none

/-- The opening's transcript plan: one claim, resuming from an aligned state. -/
def openingPlan (r : Row) : TxPlan := txPlan r (.bound .merged) 1

/-- The bound one-claim verifier program for `r` (`vpBook` of `openingPlan r`),
its statement digest over the descriptor words `desc`, its regions numbered
from `o`. -/
def openingBook (r : Row) (desc : List Nat) (o : Nat) : SemBook :=
  let p := openingPlan r
  let sts := qpStages r p
  let b := vpBook "transparent_child_opening" r p {} o
  { b with srcs := b.srcs.set 0 (txEntrySrc p.lanes.length p.arena p.nq .merged (some (spCell p.arena sts.length))
      (qpEntryMerged (paramsWordsOf desc) p.arena sts (fcShape r p) (fdShape r p) r.powBits {} o) o) }

/-- The duplex schedule of call lanes: block length and whether it is drawn from. -/
def laneCalls (ls : List CallLane) : List (Nat × Bool) := ls.map fun l => (l.inLen, l.squeezeIdx.isSome)

/-- Call lanes that absorb the stream's words in order from word `aOff` and
number their drawn-from blocks in order from `sCnt`. -/
def Contig : List CallLane → Nat → Nat → Prop
  | [], _, _ => True
  | l :: ls, aOff, sCnt => l.inOff = aOff ∧ (∀ s, l.squeezeIdx = some s → s = sCnt) ∧
      Contig ls (aOff + l.inLen) (sCnt + if l.squeezeIdx.isSome then 1 else 0)

/-- `Contig` as a decision, for the emitter to run on the plan it writes. -/
def contigB : List CallLane → Nat → Nat → Bool
  | [], _, _ => true
  | l :: ls, aOff, sCnt => l.inOff == aOff && (match l.squeezeIdx with | some s => s == sCnt | none => true) &&
      contigB ls (aOff + l.inLen) (sCnt + if l.squeezeIdx.isSome then 1 else 0)

theorem contig_of_contigB : ∀ (ls : List CallLane) (aOff sCnt : Nat), contigB ls aOff sCnt = true → Contig ls aOff sCnt
  | [], _, _, _ => trivial
  | l :: ls, aOff, sCnt, h => by
    simp only [contigB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨h1, fun s hs => ?_, contig_of_contigB ls _ _ h3⟩
    rw [hs] at h2
    simpa using h2

/-- **What the emitter decides of the opening's transcript plan**: its call lanes absorb the
stream in order from word `0` and number their drawn-from blocks in order from `0` (`contigB`);
every lane takes at most 16 words; there is a lane and fewer than `2 ^ 64`; and the grinding
word is word `0` of the block it is drawn from, where the template sets the grinding check
(`template`'s `isPow`). These are the hypotheses `txPlan_sound` and `txCalls_real` take of
the plan; `bookChecked` includes them for the plan the book's transcript chain was built from. -/
def planChecked (p : TxPlan) : Bool :=
  contigB p.lanes 0 0 && p.lanes.all (·.inLen ≤ 16) && !p.lanes.isEmpty && decide (p.lanes.length < 2 ^ 64) &&
    p.chals.all fun c => c.name != "pow" || c.word == 0

theorem planChecked_facts (p : TxPlan) (h : planChecked p = true) :
    Contig p.lanes 0 0 ∧ (∀ l ∈ p.lanes, l.inLen ≤ 16) ∧ p.lanes ≠ [] ∧ p.lanes.length < 2 ^ 64 ∧
      ∀ c ∈ p.chals, c.name = "pow" → c.word = 0 := by
  simp only [planChecked, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hc, h16⟩, hne⟩, hn⟩, hpow⟩ := h
  exact ⟨contig_of_contigB _ _ _ hc, h16, hne, hn, fun c hc hname => (hpow c hc).resolve_left (by simp [hname])⟩

/-- Word offsets in the opening's arena of its start state, its root and its
claim. -/
def stateWord (r : Row) : Nat := 2 * spCell (openingPlan r).arena r.folds.length
def rootWord (r : Row) : Nat := 2 * boundRootCell (openingPlan r).arena r.folds.length
def claimWord (r : Row) : Nat := 2 * boundClaimsCell (openingPlan r).arena r.folds.length

/-! ## The bindings -/

/-- One binding: word offsets `o` of stream `s` and `o'` of stream `s'`, five
words each. -/
abbrev Pair := Nat × Nat × Nat × Nat

/-- The pairs of five-word blocks the book binds, stream `3` being the
opening's arena: the 25 words after `qTail` of the drawn stream and the start
state; words `rootPos .. rootPos + 5` and `rootPos + 1 .. rootPos + 6` of the
absorbed stream and the root; the `cv + 1` field values from `claimOff` of the
exports (six words apart, `TransparentVm.exportWords`) and the claim. -/
def bindPairs (qTail rootPos claimOff cv stateW rootW claimW : Nat) : List Pair :=
  (List.range 5).map (fun j => (1, qTail + 5 * j, 3, stateW + 5 * j)) ++
    [(0, rootPos, 3, rootW), (0, rootPos + 1, 3, rootW + 1)] ++
    (List.range (cv + 1)).map (fun j => (2, claimOff + 6 * j, 3, claimW + 5 * j))

/-- The program of one pair `k`: its two field values (registers `3 k`,
`3 k + 1`), their sum (`3 k + 2`) and the check that the sum is zero. -/
def pairOps (k : Nat) (p : Pair) : List VOp :=
  [.input p.1 p.2.1, .input p.2.2.1 p.2.2.2, .lin 0 [(3 * k, 1), (3 * k + 1, 1)], .zero (3 * k + 2)]

def pairsOps : Nat → List Pair → List VOp
  | _, [] => []
  | k, p :: ps => pairOps k p ++ pairsOps (k + 1) ps

/-- **The binding step**: every pair's two field values are equal. -/
def bindProg (pairs : List Pair) : List VOp := pairsOps 0 pairs

/-! ## What the binding step establishes -/

open PanZk.Zkvm.BinExtVole (limbOf limbOf_ofWords_0 limbOf_ofWords_1 limbOf_ofWords_2 limbOf_ofWords_3
  limbOf_ofWords_4 coord ext_coord coord_add coord_zero)

theorem getD_len {α : Type} (l m : List α) (x : α) (d : α) : (l ++ x :: m).getD l.length d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- One pair's operations append its two values and their sum, and add the
check that the sum is zero. -/
theorem pairOps_fold (S : Streams) (k : Nat) (p : Pair) (regs : List BinExt320) (ok : Bool)
    (hl : regs.length = 3 * k) :
    (pairOps k p).foldl (vstep S) ⟨regs, ok⟩ =
      ⟨regs ++ [extAt S p.1 p.2.1, extAt S p.2.2.1 p.2.2.2,
          0 + 1 * extAt S p.1 p.2.1 + 1 * extAt S p.2.2.1 p.2.2.2],
        ok && decide (0 + 1 * extAt S p.1 p.2.1 + 1 * extAt S p.2.2.1 p.2.2.2 = 0)⟩ := by
  have g0 : (regs ++ [extAt S p.1 p.2.1] ++ [extAt S p.2.2.1 p.2.2.2]).getD (3 * k) 0 = extAt S p.1 p.2.1 := by
    rw [← hl, List.append_assoc, List.singleton_append, getD_len]
  have g1 : (regs ++ [extAt S p.1 p.2.1] ++ [extAt S p.2.2.1 p.2.2.2]).getD (3 * k + 1) 0 =
      extAt S p.2.2.1 p.2.2.2 := by
    have : 3 * k + 1 = (regs ++ [extAt S p.1 p.2.1]).length := by rw [List.length_append, hl]; rfl
    rw [this, getD_len]
  have g2 : ∀ c, (regs ++ [extAt S p.1 p.2.1] ++ [extAt S p.2.2.1 p.2.2.2] ++ [c]).getD (3 * k + 2) 0 = c := by
    intro c
    have : 3 * k + 2 = (regs ++ [extAt S p.1 p.2.1] ++ [extAt S p.2.2.1 p.2.2.2]).length := by
      rw [List.length_append, List.length_append, hl]; rfl
    rw [this, getD_len]
  simp only [pairOps, List.foldl_cons, List.foldl_nil, vstep, VSt.x, g0, g1, g2]
  simp

/-- `0 + 1 a + 1 b = 0` makes `a = b` (characteristic two). -/
theorem eq_of_sum_zero (a b : BinExt320) (h : 0 + 1 * a + 1 * b = 0) : a = b := by
  have e : (0 : BinExt320) + 1 * a + 1 * b = a + b := by
    show CommRingOps.add (CommRingOps.add CommRingOps.zero (CommRingOps.mul CommRingOps.one a))
      (CommRingOps.mul CommRingOps.one b) = CommRingOps.add a b
    rw [LawfulCommRing.one_mul, LawfulCommRing.one_mul, LawfulCommRing.zero_add]
  rw [e] at h
  apply ext_coord
  intro c _
  have := congrArg (coord · c) h
  simp only [coord_add, coord_zero] at this
  cases ha : coord a c <;> cases hb : coord b c <;> simp_all

theorem run_pairsOps (S : Streams) :
    ∀ (ps : List Pair) (k : Nat) (regs : List BinExt320) (ok : Bool), regs.length = 3 * k →
      ((pairsOps k ps).foldl (vstep S) ⟨regs, ok⟩).ok = true →
        ok = true ∧ ∀ p ∈ ps, extAt S p.1 p.2.1 = extAt S p.2.2.1 p.2.2.2
  | [], _, _, _, _, h => ⟨h, fun _ hp => absurd hp List.not_mem_nil⟩
  | p :: ps, k, regs, ok, hl, h => by
    rw [pairsOps, List.foldl_append, pairOps_fold S k p regs ok hl] at h
    obtain ⟨h1, h2⟩ := run_pairsOps S ps (k + 1) _ _ (by rw [List.length_append, hl]; rfl) h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨h1.1, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact eq_of_sum_zero _ _ h1.2
    · exact h2 q hq

/-- Equal field values at two stream offsets have equal words. -/
theorem words_of_extAt (S : Streams) (s o s' o' : Nat) (h : extAt S s o = extAt S s' o') :
    ∀ i < 5, S s (o + i) = S s' (o' + i) := by
  have hl := fun i => congrArg (fun x => limbOf x i) h
  have w : ∀ (x : BitVec 64), x.toNat % 2 ^ 64 = x.toNat := fun x => Nat.mod_eq_of_lt x.isLt
  intro i hi
  apply BitVec.eq_of_toNat_eq
  obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  · have := hl 0; simp only [extAt, limbOf_ofWords_0, w] at this; simpa using this
  · have := hl 1; simp only [extAt, limbOf_ofWords_1, w] at this; exact this
  · have := hl 2; simp only [extAt, limbOf_ofWords_2, w] at this; exact this
  · have := hl 3; simp only [extAt, limbOf_ofWords_3, w] at this; exact this
  · have := hl 4; simp only [extAt, limbOf_ofWords_4, w] at this; exact this

/-- **What an accepting run of the binding step gives**: for every pair, the
five words of the one stream equal the five words of the other. -/
theorem bind_accepts (pairs : List Pair) (S : Streams) (h : accepts (bindProg pairs) S) :
    ∀ p ∈ pairs, ∀ i < 5, S p.1 (p.2.1 + i) = S p.2.2.1 (p.2.2.2 + i) := by
  intro p hp
  exact words_of_extAt S _ _ _ _ ((run_pairsOps S pairs 0 [] true rfl h).2 p hp)

/-- The binding step reads only the four streams. -/
theorem bindProg_wf (pairs : List Pair) (h : pairs.all (fun p => p.1 < 4 && p.2.2.1 < 4) = true) :
    wellFormed 2 (bindProg pairs) = true := by
  unfold bindProg wellFormed
  suffices ∀ k, (pairsOps k pairs).all (VOp.wf 4) = true from this 0
  intro k
  induction pairs generalizing k with
  | nil => rfl
  | cons p ps ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [pairsOps, List.all_append, ih h.2 (k + 1)]
    simp [pairOps, VOp.wf, h.1.1, h.1.2]

#assert_std_axioms contig_of_contigB planChecked_facts pairOps_fold eq_of_sum_zero run_pairsOps words_of_extAt
  bind_accepts bindProg_wf

end PanZk.Zkvm.TransparentOpening
