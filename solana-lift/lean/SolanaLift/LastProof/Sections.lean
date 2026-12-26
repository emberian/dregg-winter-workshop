-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Front
import Dsig.Tooth

/-!
# The six sections before the opening in the emitted verifier

The section generators are specifications of intervals of the inline program
in `Wired`. Compare them bind by bind. After the public rows, the opening,
the weight calculation and the closing may append steps or generate functions
of their own, but they cannot replace an earlier step.
-/

namespace SolanaLift.LastProof.Sections

open SolanaLift.Asm
open Front (start claim rowN hashN readN wireN rd ws)

set_option autoImplicit false

private def Retained (l : List Step) (b : Build) : Prop :=
  ∃ tail, b.steps.toList = l ++ tail

private theorem retained_refl (b : Build) : Retained b.steps.toList b :=
  ⟨[], (List.append_nil _).symm⟩

private theorem retained_push {l : List Step} {b : Build} {s : Step} (h : Retained l b) :
    Retained l { b with steps := b.steps.push s } := by
  obtain ⟨tail, e⟩ := h
  exact ⟨tail ++ [s], by rw [toList_put, e, List.append_assoc]⟩

private theorem stable (p : Plan) (l : List Step) : Stable p (Retained l) where
  congr _ _ e _ _ h := by unfold Retained at *; rw [e]; exact h
  push _ _ _ h := retained_push h

private theorem any_put {l : List Step} {s : Step} : KeepsG (Retained l) (put s) :=
  ⟨fun _ h => retained_push (s := s) h⟩

private theorem part {α : Type} {l : List Step} {g : Gen α} : KeepsG (Retained l) (inFunction g) := by
  refine ⟨fun b h => ?_⟩
  obtain ⟨tail, e⟩ := h
  let t := (g.run { b with steps := #[] }).2
  let s := Step.part (t.partsAt + t.parts.size) t.steps.toList
  refine ⟨tail ++ [s], ?_⟩
  change (b.steps.push s).toList = _
  rw [Array.toList_push, e, List.append_assoc]

set_option maxHeartbeats 2000000 in
private theorem opening {l : List Step} {p : Plan} {pr cap0 capAt claim : Nat} :
    KeepsG (Retained l) (openingG p pr cap0 capAt claim) := by
  unfold openingG
  dsimp only
  keeps (stable p l)
  all_goals exact any_put

/-- Compare generators before instantiating any addresses or the plan. -/
private structure Begins {α β : Type} (x : Gen α) (y : Gen β) : Prop where
  run : ∀ b, Retained (x.run b).2.steps.toList (y.run b).2

private theorem common {α β γ : Type} {x : Gen α} {f : α → Gen β} {g : α → Gen γ}
    (h : ∀ a, Begins (f a) (g a)) : Begins (x >>= f) (x >>= g) :=
  ⟨fun b => (h (x.run b).1).run (x.run b).2⟩

private theorem done {α β : Type} {a : α} {g : Gen β} (h : ∀ l, KeepsG (Retained l) g) :
    Begins (pure a) g := ⟨fun b => (h b.steps.toList).run b (retained_refl b)⟩

/-- Compose the six existing generators, including the three intervening
marks that are outside the preceding helper. -/
def throughPublic (p : Plan) (name : List UInt64) : Gen (Nat × Nat) := do
  let (s, claim, _) ← cellsPart p name
  mark
  let (xi, powers, _, b128, b256, r) ← rowsG p s proofAt claim
  mark
  let _ ← hashPart p s.one s.naught claim
  mark
  readsPart p proofAt claim (rd p)
  wiresPart p proofAt s.one claim r (ws p)
  pubG xi powers b128 b256

private theorem nested {α β γ δ : Type} {x : Gen α}
    {f : α → Gen β} {k : β → Gen γ} {g : α → Gen δ}
    (h : ∀ a, Begins (f a >>= k) (g a)) : Begins ((x >>= f) >>= k) (x >>= g) :=
  ⟨fun b => (h (x.run b).1).run (x.run b).2⟩

private theorem result {α β γ : Type} {a : α} {f : α → Gen β} {g : Gen γ}
    (h : Begins (f a) g) : Begins (pure a >>= f) g := ⟨fun b => h.run b⟩

private theorem optional {α β γ : Type} {c : Prop} [Decidable c]
    {x y : Gen α} {k : α → Gen β} {u v : Gen γ}
    (hx : Begins (x >>= k) u) (hy : Begins (y >>= k) v) :
    Begins ((if c then x else y) >>= k) (if c then u else v) := by
  split
  · exact hx
  · exact hy

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem throughPublic_begins (p : Plan) (name : List UInt64) (capAt : Nat) :
    Begins (throughPublic p name) (mainG p name capAt) := by
  dsimp only [throughPublic, mainG, cellsPart, rowsG, hashPart, readsPart, wiresPart, pubG,
    rd, rowsEnd, ws, readsAddr, proofAt]
  apply nested
  intro s
  apply nested
  intro c
  apply nested
  intro _
  apply nested
  rintro ⟨z, t⟩
  apply result
  dsimp only
  repeat' first
    | ((with_reducible apply nested); intro)
    | ((with_reducible apply result); try dsimp only)
    | ((with_reducible apply common); intro)
    | (with_reducible apply optional)
  all_goals
    with_reducible apply done
    intro l
    keeps (stable p l)
    all_goals first | (with_reducible exact opening) | (with_reducible exact part)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
/-- Both the tracing and production builds execute this same composition,
including its rows and public-word generators, without any bound on the plan. -/
theorem generated_prefix (p : Plan) (cap : ByteArray) (marks : Bool) :
    ∃ tail, mainSteps p cap marks =
      ((throughPublic p (circuitName p cap)).run { marks, partsAt := fParts p }).2.steps.toList ++ tail := by
  have h := (throughPublic_begins p (circuitName p cap) rootTable.size).run { marks, partsAt := fParts p }
  unfold mainSteps built
  unfold Retained at h
  exact h

private theorem initial {α β : Type} {x : Gen α} {f : α → Gen β}
    (h : ∀ a l, KeepsG (Retained l) (f a)) : Begins x (x >>= f) :=
  ⟨fun b => (h (x.run b).1 (x.run b).2.steps.toList).run _ (retained_refl (x.run b).2)⟩

set_option maxHeartbeats 2000000 in
private theorem cells_begins (p : Plan) (name : List UInt64) :
    Begins (cellsPart p name) (throughPublic p name) := by
  unfold throughPublic
  apply initial
  rintro ⟨s, c, zt⟩ l
  simp only [rowsG, hashPart, readsPart, wiresPart, pubG]
  keeps (stable p l)
  all_goals exact part

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
/-- The cells are retained by every later section, independently of all
room bounds and of whether there are cuts or columns. -/
theorem cells_prefix (p : Plan) (cap : ByteArray) :
    (mainSteps p cap false).take (cellsSteps p (circuitName p cap)).length =
      cellsSteps p (circuitName p cap) := by
  let b : Build := { marks := false, partsAt := fParts p }
  let name := circuitName p cap
  obtain ⟨t, h⟩ := (throughPublic_begins p name rootTable.size).run b
  obtain ⟨u, g⟩ := (cells_begins p name).run b
  have e := (cellsPart_makes p name b rfl rfl (Nat.le_refl _)).2.steps
  change ((cellsPart p name).run b).2.steps.toList = [] ++ cellsSteps p name at e
  unfold mainSteps built
  rw [h, g, e, List.nil_append, List.append_assoc]
  exact List.take_left

/-- The values theorem now reads the corresponding prefix of the finished
verifier, with the environment and the name of this particular circuit. -/
theorem cells_emitted (p : Plan) (cap : ByteArray) (I : Bytes)
    (hcap : capBytes p < 2 ^ 32) (hfit : proofAt + p.cellsAt + 144 * p.n + 24 + p.bytes < 2 ^ 64)
    (hroom : cellsN + 24 * cellsRooms p ≤ input) :
    CellsVals p (circuitName p cap) I cellsN (initV I) (runV (envOf p cap false) I
      ((mainSteps p cap false).take (cellsSteps p (circuitName p cap)).length) (initV I)) := by
  rw [cells_prefix]
  exact cells_vals (flat_val (envOf p cap false) I) p (circuitName p cap) cellsN (initV I) _
    (by simp only [circuitName, List.length_map, List.length_range]) hcap hfit (Nat.le_refl _) hroom rfl

def pubAt (p : Plan) : Nat := wireN p + 24 * wiresRooms p

def hashCode (p : Plan) : List Step :=
  hashBodyL p cellsN (cellsN + 24) claim (hashN p)

def beforeHash (p : Plan) (name : List UInt64) : List Step :=
  cellsSteps p name ++ rowsL p (start p) proofAt claim (rowN p)

def publicSteps (p : Plan) : List Step :=
  let powers := rowsPowers p (rowN p)
  pubL (rowN p) powers (powers + 1560) (powers + 1584) (pubAt p)

def steps (p : Plan) (name : List UInt64) : List Step :=
  Front.steps p name ++ publicSteps p

private theorem below_top {b b' : Build} {l : List Step} {k : Nat} (g : Grown b b' l k) :
    b'.next ≤ b'.top := by rw [g.next, g.top]; exact Nat.le_max_right _ _

private theorem hash_wp {p : Plan} {one naught claim : Nat} {b : Build} {Q : Nat × Nat → Build → Prop}
    (hone : one + 24 ≤ b.next) (hr : b.next + 24 * hashRooms p ≤ input)
    (hm : b.marks = false) (ht : b.next ≤ b.top)
    (k : ∀ t, HashGrown p one naught claim b t → Q (b.next, b.next + 24 * p.n) t) :
    wpG (hashPart p one naught claim) Q b := by
  obtain ⟨e, g⟩ := hashPart_run p one naught claim b hone hr hm ht
  unfold wpG
  rw [e]
  exact k _ g

set_option maxHeartbeats 1200000 in
private theorem made (p : Plan) (name : List UInt64) (hk : p.nch ≤ 12) :
    wpG (throughPublic p name) (fun a b =>
      a = (pubAt p, pubAt p + 504) ∧ b.next = pubAt p + 24 * 22 ∧ b.steps.toList = steps p name)
      { marks := false, partsAt := fParts p } := by
  have hk' : p.k ≤ 19 := by unfold Plan.nch at hk; omega
  have hC : cellsN = 12884902016 := rfl
  have hI : input = 17179869184 := rfl
  have hP : proofAt = input + 472 := rfl
  have hA : rowN p = cellsN + 24 * (2 * (11 + p.k) + 14) := rfl
  have hB : hashN p = rowN p + 24 * (2 * p.k + 89) := rfl
  have hD : readN p = hashN p + 24 * (11 + p.k + 14) := rfl
  have hE : wireN p = readN p + 24 * (p.k + 9) := rfl
  have hF : pubAt p = wireN p + 24 * (p.k + 9) := rfl
  unfold throughPublic
  rw [wpG_bind]
  refine Makes.wpG (cellsPart_makes p name) rfl rfl (Nat.le_refl _) fun b₁ g₁ => ?_
  have n₁ : b₁.next = rowN p := g₁.next
  have m₁ : b₁.marks = false := g₁.marks
  dsimp only
  rw [wpG_bind, wpG_mark, m₁, ite_eq_right Bool.false_ne_true, wpG_bind]
  refine Makes.wpG (rowsG_makes false p (start p) proofAt claim (rowN p)
    (by change cellsN + 72 + 24 ≤ _; omega) (by change hashN p ≤ _; omega)) n₁ m₁ (below_top g₁) fun b₂ g₂ => ?_
  have n₂ : b₂.next = hashN p := by rw [g₂.next, n₁]; rfl
  have m₂ : b₂.marks = false := g₂.marks.trans m₁
  dsimp only
  rw [wpG_bind, wpG_mark, m₂, ite_eq_right Bool.false_ne_true, wpG_bind]
  have hr : b₂.next + 24 * hashRooms p ≤ input := by
    unfold hashRooms bodyRooms Plan.n; omega
  refine hash_wp (p := p) (by change cellsN + 24 ≤ b₂.next; omega) hr m₂ (below_top g₂) fun b₃ g₃ => ?_
  have n₃ : b₃.next = readN p := by rw [g₃.next, n₂]; rfl
  have m₃ : b₃.marks = false := g₃.marks.trans m₂
  have t₃ : b₃.next ≤ b₃.top := by rw [g₃.next, g₃.top]; unfold hashRooms; omega
  rw [wpG_bind, wpG_mark, m₃, ite_eq_right Bool.false_ne_true, wpG_bind]
  refine Makes.wpG (readsPart_makes p proofAt claim (rd p) (readN p) (by unfold claim; omega))
    n₃ m₃ t₃ fun b₄ g₄ => ?_
  have n₄ : b₄.next = wireN p := by rw [g₄.next, n₃]; rfl
  have m₄ : b₄.marks = false := g₄.marks.trans m₃
  rw [wpG_bind]
  refine Makes.wpG (wiresPart_makes p proofAt cellsN claim (rowsR p (rowN p)) (ws p) (wireN p)
    (by unfold claim; omega) (by change pubAt p ≤ _; omega)) n₄ m₄ (below_top g₄) fun b₅ g₅ => ?_
  have n₅ : b₅.next = pubAt p := by rw [g₅.next, n₄]; rfl
  refine Makes.wpG (pubG_makes false _ _ _ _ (pubAt p)) n₅ (g₅.marks.trans m₄) (below_top g₅) fun b₆ g₆ => ?_
  refine ⟨rfl, by rw [g₆.next, n₅], ?_⟩
  rw [g₆.steps, g₅.steps, g₄.steps, g₃.steps, g₂.steps, g₁.steps,
    g₂.partsAt, g₁.partsAt, g₂.parts, g₁.parts, n₂]
  rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
/-- The actual program begins with all six sections at their computed offsets.
The optional columns are present exactly when the plan asks for them. -/
theorem emitted (p : Plan) (cap : ByteArray) (hk : p.nch ≤ 12) :
    ∃ tail, mainSteps p cap false = steps p (circuitName p cap) ++ tail := by
  have h := generated_prefix p cap false
  rw [(made p (circuitName p cap) hk).2.2] at h
  exact h

/-- Cut and single-call verifiers have exactly this sum-check prefix,
ending immediately before the public words. -/
theorem beforePublic_prefix (p : Plan) (cap : ByteArray) (hk : p.nch ≤ 12) :
    (mainSteps p cap false).take (Front.steps p (circuitName p cap)).length =
      Front.steps p (circuitName p cap) := by
  obtain ⟨tail, h⟩ := emitted p cap hk
  rw [h, steps, List.append_assoc]
  exact List.take_left

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
open Dsig.LastProof.Ext in
/-- The verifier facts and the separately established opening suffice for
the full check. The generator supplies the exact prefix required by `Front.accepts`. -/
theorem accepts (p : Plan) (hp : Front.Layout p) (cap : ByteArray) (I : Bytes) (T : Nat → Ext) :
    Front.Opened p (circuitName p cap) I T →
    (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts →
    Dsig.LastProof.AcceptsH p.k p.nch (PanZk.Zkvm.LastProofSteps.pubOf (stmtOf I)) p.cols T
      (Front.coins p (circuitName p cap) I) (Front.sent p (circuitName p cap) I) :=
  Front.accepts p hp cap I T (beforePublic_prefix p cap hp.2.2.1)

/-- Every listed plan, with any choice of column layout or cuts. -/
theorem supported (p : Plan) (hp : p ∈ plans) (cols : Option (Nat × Nat)) (cuts : List Cut) (cap : ByteArray) :
    let q := {p with cols, cuts}
    ∃ tail, mainSteps q cap false = steps q (circuitName q cap) ++ tail := by
  apply emitted
  change p.nch ≤ 12
  simp only [plans, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The hash part at this index really is installed in the emitted function table. -/
theorem hash_installed (p : Plan) (cap : ByteArray) (hk : p.nch ≤ 12) :
    (verifier p cap).functions[fParts p]? = some (.all ((hashCode p).map Step.code)) := by
  obtain ⟨tail, h⟩ := emitted p cap hk
  have hm : Step.part (fParts p) (hashCode p) ∈ mainSteps p cap false := by
    rw [h]
    simp only [steps, Front.steps, Front.hashSteps, hashCode, List.mem_append, List.mem_cons]
    exact .inl (.inl (.inl (.inl (.inr (.inl trivial)))))
  exact (mainSteps_placed p cap false _ hm).1

private theorem loop_length (c x b powers m : Nat) :
    (pubLoopL c x b powers m).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold pubLoopL at *
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    change 2 * m + 2 = _
    omega

private theorem loop_word (c x b powers m j : Nat) (hj : j < m) :
    (pubLoopL c x b powers m)[2 * j]? = some (.word b (statementAt + 8 * j) powers) := by
  have split : List.range m = List.range (j + 1) ++ (List.range (m - (j + 1))).map (j + 1 + ·) := by
    rw [← List.range_add, Nat.add_sub_of_le hj]
  unfold pubLoopL
  rw [split, List.flatMap_append, List.getElem?_append_left (by
    change 2 * j < (pubLoopL c x b powers (j + 1)).length
    rw [loop_length]; omega)]
  rw [List.range_succ, List.flatMap_append, List.getElem?_append_right (by
    change (pubLoopL c x b powers j).length ≤ 2 * j
    rw [loop_length]; exact Nat.le_refl _)]
  change (_ : List Step)[2 * j - (pubLoopL c x b powers j).length]? = _
  rw [loop_length, Nat.sub_self]
  rfl

/-- Word `j` of the actual statement is fetched at the corresponding instruction
in the public section. Both its byte address and power table are fixed. -/
theorem public_word (p : Plan) (cap : ByteArray) (hk : p.nch ≤ 12) (j : Nat) (hj : j < statementWords) :
    (mainSteps p cap false)[(Front.steps p (circuitName p cap)).length + (5 + 2 * j)]? =
      some (.word (pubAt p + 480) (statementAt + 8 * j) (rowsPowers p (rowN p))) := by
  obtain ⟨tail, h⟩ := emitted p cap hk
  rw [h, steps, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  simp only [publicSteps, pubL]
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by change 5 ≤ 5 + 2 * j; omega)]
  change (_ : List Step)[5 + 2 * j - 5]? = _
  rw [Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [loop_length]; omega)]
  exact loop_word _ _ _ _ _ _ hj

/-- At the hash boundary, changing the function index is observable even
when every preceding step, the entire body and all later data are unchanged. -/
#tooth wrong_hash_index : ∀ (p : Plan) (cap : ByteArray), p.nch ≤ 12 →
    ∀ (f : Nat) (tail : List Step), f ≠ fParts p →
      mainSteps p cap false ≠ beforeHash p (circuitName p cap) ++ .part f (hashCode p) :: tail := by
  intro p cap hk f tail hne h
  obtain ⟨rest, e⟩ := emitted p cap hk
  rw [e] at h
  simp only [steps, Front.steps, Front.hashSteps, beforeHash, hashCode, List.append_assoc,
    List.cons_append, List.append_cancel_left_eq, List.cons.injEq] at h
  exact hne (Step.part.inj h.1).1.symm

#assert_std_axioms SolanaLift.LastProof.Sections.generated_prefix
  SolanaLift.LastProof.Sections.emitted SolanaLift.LastProof.Sections.supported
  SolanaLift.LastProof.Sections.beforePublic_prefix SolanaLift.LastProof.Sections.accepts
  SolanaLift.LastProof.Sections.cells_prefix SolanaLift.LastProof.Sections.cells_emitted
  SolanaLift.LastProof.Sections.public_word SolanaLift.LastProof.Sections.hash_installed SolanaLift.LastProof.Sections.wrong_hash_index

end SolanaLift.LastProof.Sections
