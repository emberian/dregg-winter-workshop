-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.FrontPlans
import SolanaLift.LastProof.InstalledRoots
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

def Retained (l : List Step) (b : Build) : Prop :=
  ∃ tail, b.steps.toList = l ++ tail

private theorem retained_refl (b : Build) : Retained b.steps.toList b :=
  ⟨[], (List.append_nil _).symm⟩

private theorem retained_push {l : List Step} {b : Build} {s : Step} (h : Retained l b) :
    Retained l { b with steps := b.steps.push s } := by
  obtain ⟨tail, e⟩ := h
  exact ⟨tail ++ [s], by rw [toList_put, e, List.append_assoc]⟩

theorem stable (p : Plan) (l : List Step) : Stable p (Retained l) where
  congr _ _ e _ _ h := by unfold Retained at *; rw [e]; exact h
  push _ _ _ h := retained_push h

private theorem any_put {l : List Step} {s : Step} : KeepsG (Retained l) (put s) :=
  ⟨fun _ h => retained_push (s := s) h⟩

theorem part {α : Type} {l : List Step} {g : Gen α} : KeepsG (Retained l) (inFunction g) := by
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
structure Begins {α β : Type} (x : Gen α) (y : Gen β) : Prop where
  run : ∀ b, Retained (x.run b).2.steps.toList (y.run b).2

theorem common {α β γ : Type} {x : Gen α} {f : α → Gen β} {g : α → Gen γ}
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

theorem nested {α β γ δ : Type} {x : Gen α}
    {f : α → Gen β} {k : β → Gen γ} {g : α → Gen δ}
    (h : ∀ a, Begins (f a >>= k) (g a)) : Begins ((x >>= f) >>= k) (x >>= g) :=
  ⟨fun b => (h (x.run b).1).run (x.run b).2⟩

theorem result {α β γ : Type} {a : α} {f : α → Gen β} {g : Gen γ}
    (h : Begins (f a) g) : Begins (pure a >>= f) g := ⟨fun b => h.run b⟩

theorem optional {α β γ : Type} {c : Prop} [Decidable c]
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

theorem initial {α β : Type} {x : Gen α} {f : α → Gen β}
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

theorem below_top {b b' : Build} {l : List Step} {k : Nat} (g : Grown b b' l k) :
    b'.next ≤ b'.top := by rw [g.next, g.top]; exact Nat.le_max_right _ _

theorem hash_wp {p : Plan} {one naught claim : Nat} {b : Build} {Q : Nat × Nat → Build → Prop}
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

open Dsig.LastProof.Ext Dsig.Piop RowsSpec
open Front (hashSteps afterHash)
open PanZk.Zkvm.LastProofSteps (pubOf)

/-! ## The value of the public rows in the actual run -/

/-- The hash part and optional columns preserve the row point and powers.
They also discharge their own read obligations starting from an ok state. -/
private theorem hash_frame (E : Env) (I : Bytes) (p : Plan) (σ : VSt) (d : List UInt8)
    (h1 : σ.elts cellsN = some (natToRing 1)) (h0 : σ.elts (cellsN + 24) = some (natToRing 0))
    (hd : σ.dig = d) (hk : p.k ≤ 18) (hf : colAddr p + 24 ≤ 2 ^ 64)
    (σ' : VSt) (he : runS (Step.val E I) (hashSteps p) σ = σ') :
    (σ.ok → σ'.ok) ∧ σ'.pool = σ.pool ∧
    σ'.dig = afterHash p I d ∧
    (∀ j, j < Plan.hashReads → σ'.elts (hvAddr p + 24 * j) = some (sentHv p I j)) ∧
    (p.cols.isSome = true → σ'.elts (colAddr p) = some (sentCol p I)) ∧
    ∀ x, (x + 24 ≤ claim ∨ claim + 24 ≤ x) → (x + 24 ≤ hashN p ∨ input ≤ x) →
      x < hashAddr p → σ'.elts x = σ.elts x := by
  have := heap_eq
  have := input_eq
  have hN : hashN p = heap + 128 + 24 * (2 * (11 + p.k) + 14) + 24 * (2 * p.k + 89) := rfl
  have hc : claim = heap + 128 + 96 := rfl
  have ho : cellsN = heap + 128 := rfl
  have hr : hashRooms p = p.n + 14 + (p.n + 94) := rfl
  have hn : p.n = 11 + p.k := rfl
  obtain ⟨a,b,c⟩ := hash_section E I p cellsN (cellsN + 24) claim (hashN p) (fParts p) d σ hd h1 h0
    (by unfold Room; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hf (by omega)
  subst σ'
  change (σ.ok → (runV E I (hashSteps p) σ).ok) ∧ (runV E I (hashSteps p) σ).pool = σ.pool ∧
    (runV E I (hashSteps p) σ).dig = _ ∧
    (∀ j, j < Plan.hashReads → (runV E I (hashSteps p) σ).elts (hvAddr p + 24 * j) = _) ∧
    (p.cols.isSome = true → (runV E I (hashSteps p) σ).elts (colAddr p) = _) ∧
    ∀ x, _ → _ → _ → (runV E I (hashSteps p) σ).elts x = _
  unfold hashSteps afterHash
  generalize Step.val E I (.part (fParts p) (hashBodyL p cellsN (cellsN + 24) claim (hashN p))) σ = t at a b c ⊢
  have hv : ∀ j, j < Plan.hashReads → t.elts (hvAddr p + 24 * j) = some (sentHv p I j) := by
    intro j hj
    have e := a.sent (6 * (p.k + 5) + 30 + j) (by rw [hashCount_eq]; unfold Plan.hashReads at hj; omega)
    rw [show hashAddr p + 24 * (6 * (p.k + 5) + 30 + j) = hvAddr p + 24 * j by unfold hvAddr; omega] at e
    exact e
  cases hcol : p.cols.isSome with
  | false =>
    rw [c hcol]
    exact ⟨a.ok, a.pool, a.digest, hv, (by simp [hcol]), fun x hx hy hz => a.frame x hx (by omega) hz⟩
  | true =>
    have u := b hcol
    have read : ∀ j, j < Plan.hashReads →
        (runV E I (.part (fParts p) (hashBodyL p cellsN (cellsN + 24) claim (hashN p)) ::
          colsL p (hashN p + 24 * p.n)) σ).elts (hvAddr p + 24 * j) = some (sentHv p I j) := by
      intro j hj
      have := hashAddr_ge p
      have : input ≤ hvAddr p := by unfold hvAddr; omega
      rw [u.frame _ (by omega) (.inl (by unfold colAddr; omega))]
      exact hv j hj
    refine ⟨fun h => u.ok (a.ok h), u.pool.trans a.pool, u.digest, read, fun _ => u.col, fun x hx hy hz => ?_⟩
    have := colAddr_eq p
    rw [u.frame x (by omega) (by omega)]
    exact a.frame x hx (by omega) hz

def publicDigest (p : Plan) (name : List UInt64) (I : Bytes) : List UInt8 :=
  digWires p I (digReads p I (afterHash p I (digRows p I (digCells p name I))))

/-- The messages still present when the public rows have been evaluated.
All addresses are offsets in the same proof, including the optional column. -/
structure Inputs (p : Plan) (I : Bytes) (σ : VSt) : Prop where
  ood : σ.elts (proofAt + capBytes p) = some (elt I (proofAt + capBytes p))
  t : σ.elts (cellsAddr p + 144 * p.n) = some (tCells p I)
  rows : ∀ j, j < 20 → σ.elts (rowsEnd p + 24 * j) = some (rowVal p I j)
  hv : ∀ j, j < Plan.hashReads → σ.elts (hvAddr p + 24 * j) = some (sentHv p I j)
  col : p.cols.isSome = true → σ.elts (colAddr p) = some (sentCol p I)
  m : ∀ j, j < 3 → σ.elts (ws p + 96 + 24 * j) = some (mReads p I j)
  e : ∀ i, i < 4 * p.nch →
    σ.elts (wiresAddr p + 24 * (p.nch + 1) * p.k + 24 * i) = some (eWires p I (i / p.nch) (i % p.nch))
  pool : σ.pool = proofAt + p.bytes

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
private theorem public_run (p : Plan) (hp : Front.Layout p) (name : List UInt64) (hn : name.length = 4)
    (E : Env) (I : Bytes) :
    Inputs p I (runV E I (steps p name) (initV I)) ∧
    (runV E I (steps p name) (initV I)).ok ∧
    PubVals I (publicDigest p name I) (betaC p name I) (xiC (digCells p name I)) (pubAt p)
      (runV E I (Front.steps p name) (initV I)) (runV E I (steps p name) (initV I)) := by
  obtain ⟨-, hk, hnch, hcap, hf1, hf2, hf3, hf4, hf5⟩ := hp
  have := heap_eq
  have := input_eq
  have hO : cellsN = heap + 128 := rfl
  have hC : claim = cellsN + 96 := rfl
  have hN : rowN p = cellsN + 24 * (2 * (11 + p.k) + 14) := rfl
  have hH : hashN p = rowN p + 24 * (2 * p.k + 89) := rfl
  have hR : rowsR p (rowN p) = rowN p + 96 + 24 * p.k + 1632 := rfl
  have hD : readN p = hashN p + 24 * (11 + p.k + 14) := rfl
  have hW : wireN p = readN p + 24 * (p.k + 9) := rfl
  have ha : input ≤ rowsAddr p := by
    have : proofAt = input + 472 := rfl
    unfold rowsAddr; omega
  have hb : hashAddr p = rowsAddr p + 4 * 24 * p.k + 20 * 24 := by
    unfold hashAddr rowsAddr Plan.hashAt Plan.fe Plan.rowValues; omega
  have hc : input ≤ readsAddr p := by
    have : proofAt = input + 472 := rfl
    unfold readsAddr; omega
  have hw : input ≤ ws p := by unfold ws; omega
  have aO : RoomA cellsN := by unfold RoomA; omega
  have aC : Room claim 24 := by unfold Room; omega
  have hP : rowsPowers p (rowN p) = rowN p + 96 + 24 * p.k := rfl
  have hU : pubAt p = wireN p + 24 * (p.k + 9) := rfl
  have hwA : input ≤ wiresAddr p := by
    have : proofAt = input + 472 := rfl
    unfold wiresAddr; omega
  simp only [steps, Front.steps, runV_eq, runS_append]
  have h1 := cells_vals (flat_val E I) p name cellsN (initV I)
    (runS (Step.val E I) (cellsSteps p name) (initV I)) hn hcap hf1 (Nat.le_refl _) (by change rowN p ≤ input; omega) rfl
  generalize runS (Step.val E I) (cellsSteps p name) (initV I) = s1 at h1 ⊢
  have h2 := rows_vals (flat_val E I) p (start p) (digCells p name I) (betaC p name I) claim (rowN p) s1 _
    (by unfold RoomA; omega) (by unfold rowsRooms; omega) aO
    (by change cellsN + 24 ≤ rowN p; omega) (by change RoomA (cellsN + 24); unfold RoomA; omega)
    (by change cellsN + 24 + 24 ≤ rowN p; omega) (by change RoomA (cellsN + 72); unfold RoomA; omega)
    (by change cellsN + 72 + 24 ≤ rowN p; omega) (by unfold RoomA; omega) (by omega)
    (by change claim ≠ cellsN; omega) (by change claim ≠ cellsN + 24; omega)
    hf2 h1.dig h1.one h1.naught h1.beta rfl
  generalize runS (Step.val E I) (rowsL p (start p) proofAt claim (rowN p)) s1 = s2 at h2 ⊢
  have one2 : s2.elts cellsN = some (natToRing 1) := by
    rw [h2.frame _ (.inl aO) (.inl (by omega)) (by omega) (.inl (by omega))]
    exact h1.one
  have zero2 : s2.elts (cellsN + 24) = some (natToRing 0) := by
    rw [h2.frame _ (.inl (by unfold RoomA; omega)) (.inl (by omega)) (by omega) (.inl (by omega))]
    exact h1.naught
  obtain ⟨o3,pool3,d3,hv3,col3,x3⟩ := hash_frame E I p s2 _ one2 zero2 h2.dig hk hf3 _ rfl
  generalize runS (Step.val E I) (hashSteps p) s2 = s3 at pool3 d3 o3 hv3 col3 x3 ⊢
  have rd3 : ∀ t i, t < 4 → i < 3 → input ≤ rd p t i ∧ s3.elts (rd p t i) = some (rdRows p I t i) := by
    intro t i ht hi
    have e : rd p t i = rowsAddr p + 96 * p.k + 24 * (3 * t + i) := rfl
    refine ⟨by omega, ?_⟩
    rw [x3 _ (by omega) (by omega) (by omega)]
    have z := h2.sent (4 * p.k + (3 * t + i)) (by omega)
    rw [show rowsAddr p + 24 * (4 * p.k + (3 * t + i)) = rd p t i by omega] at z
    exact z
  have h4 := reads_vals (flat_val E I) p _ (rd p) (rdRows p I) (readN p) claim s3 _ hnch hf4 aC
    (by omega) (by unfold readsRooms; omega) rd3 d3 rfl
  generalize runS (Step.val E I) (readsL p proofAt claim (rd p) (readN p)) s3 = s4 at h4 ⊢
  have one4 : s4.elts cellsN = some (natToRing 1) := by
    rw [h4.frame _ (by omega) (.inl (by omega)) (.inl (by omega)), x3 _ (by omega) (by omega) (by omega)]
    exact one2
  have r4 : ∀ i, i < p.k → s4.elts (rowsR p (rowN p) + 24 * i) = some (rowsRC p I (digCells p name I) i) := by
    intro i hi
    rw [h4.frame _ (by omega) (.inl (by omega)) (.inl (by omega)), x3 _ (by omega) (by omega) (by omega)]
    exact h2.r i hi
  have w4 : ∀ t, t < 4 → s4.elts (ws p + 24 * t) = some (wReads p I t) := by
    intro t ht
    have z := h4.sent (2 * (p.k + 5) + t) (by omega)
    rw [show readsAddr p + 24 * (2 * (p.k + 5) + t) = ws p + 24 * t by unfold ws; omega] at z
    exact z
  have h5 := wires_vals (flat_val E I) p _ (wReads p I) (rowsRC p I (digCells p name I)) cellsN claim
    (rowsR p (rowN p)) (ws p) (wireN p) s4 _ hnch hf5 (by omega) (by omega) (by omega) (by omega)
    (by unfold wiresRooms; omega) hw one4 r4 w4 h4.dig rfl
  generalize runS (Step.val E I) (wiresL p proofAt cellsN claim (rowsR p (rowN p)) (ws p) (wireN p)) s4 = s5 at h5 ⊢
  have keep : ∀ x, rowN p ≤ x → x + 24 ≤ hashN p → s5.elts x = s2.elts x := by
    intro x hx hy
    rw [h5.frame x (by omega) (.inl (by omega)) (.inl (by omega)),
      h4.frame x (by omega) (.inl (by omega)) (.inl (by omega)),
      x3 x (by omega) (.inl hy) (by omega)]
  have q : PubVals I (publicDigest p name I) (betaC p name I) (xiC (digCells p name I)) (pubAt p)
      s5 (runS (Step.val E I) (publicSteps p) s5) := by
    refine pub_vals (flat_val E I) (rowN p) (rowsPowers p (rowN p))
      (rowsPowers p (rowN p) + 1560) (rowsPowers p (rowN p) + 1584) (pubAt p)
      _ _ _ s5 _ rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      h5.dig ?_ ?_ ?_ ?_
    · intro i hi
      rw [keep _ (by omega) (by omega)]
      exact h2.xi i hi
    · intro i hi
      rw [keep _ (by omega) (by omega)]
      exact h2.powers i hi
    · rw [keep _ (by omega) (by omega)]
      exact h2.b128
    · rw [keep _ (by omega) (by omega)]
      exact h2.b256
  refine ⟨?_, q.ok (h5.ok (h4.ok (o3 (h2.ok (h1.ok trivial))))), q⟩
  generalize runS (Step.val E I) (publicSteps p) s5 = s6 at q ⊢
  have hpr : proofAt = input + 472 := rfl
  have ho : cellsAddr p = proofAt + capBytes p + 24 := rfl
  have ht : rowsAddr p = cellsAddr p + 144 * p.n + 24 := by
    unfold rowsAddr cellsAddr Plan.rowsAt Plan.fe; omega
  have he : rowsEnd p = rowsAddr p + 96 * p.k := rfl
  have hv : hvAddr p = hashAddr p + 144 * (p.k + 5) + 120 * 6 := rfl
  have hc0 : colAddr p = hvAddr p + 24 * Plan.hashReads := rfl
  have hr : readsAddr p = colAddr p + (if p.cols.isSome then 24 else 0) := by
    unfold readsAddr colAddr hvAddr hashAddr Plan.readsAt Plan.hashBytes Plan.hashReads Plan.fe
    split <;> omega
  have hl : wiresAddr p = readsAddr p + 48 * (p.k + 5) + 168 := by
    unfold wiresAddr readsAddr Plan.wiresAt Plan.fe; omega
  have hw0 : ws p = readsAddr p + 48 * (p.k + 5) := rfl
  have b5 : ∀ x, input ≤ x → x < wiresAddr p → s6.elts x = s4.elts x := by
    intro x hx hy
    rw [q.frame _ (.inr (by omega)), h5.frame _ (by omega) (.inr (by unfold wiresRooms; omega)) (.inl hy)]
  have b4 : ∀ x, input ≤ x → x < readsAddr p → s6.elts x = s3.elts x := by
    intro x hx hy
    rw [b5 x hx (by omega), h4.frame _ (by omega) (.inr (by unfold readsRooms; omega)) (.inl hy)]
  have b3 : ∀ x, input ≤ x → x < hashAddr p → s6.elts x = s2.elts x := by
    intro x hx hy
    rw [b4 x hx (by omega), x3 _ (by omega) (.inr hx) hy]
  have b2 : ∀ x, input ≤ x → x < rowsAddr p → s6.elts x = s1.elts x := by
    intro x hx hy
    rw [b3 x hx (by omega), h2.frame _ (.inr hx) (.inr (by unfold rowsRooms; omega)) (by omega) (.inl hy)]
  constructor
  · rw [b2 _ (by omega) (by omega)]
    exact h1.ood
  · rw [b2 _ (by omega) (by omega)]
    have e := h1.sent (6 * p.n) (by omega)
    rw [show cellsAddr p + 24 * (6 * p.n) = cellsAddr p + 144 * p.n by omega] at e
    exact e
  · intro j hj
    rw [b3 _ (by omega) (by omega)]
    have e := h2.sent (4 * p.k + j) (by omega)
    rw [show rowsAddr p + 24 * (4 * p.k + j) = rowsEnd p + 24 * j by omega] at e
    exact e
  · intro j hj
    rw [b4 _ (by omega) (by omega)]
    exact hv3 j hj
  · intro hcol
    rw [ite_eq_left hcol] at hr
    rw [b4 _ (by omega) (by omega)]
    exact col3 hcol
  · intro j hj
    rw [b5 _ (by omega) (by omega)]
    have e := h4.sent (2 * (p.k + 5) + 4 + j) (by omega)
    rw [show readsAddr p + 24 * (2 * (p.k + 5) + 4 + j) = ws p + 96 + 24 * j by omega] at e
    exact e
  · intro i hi
    rw [q.frame _ (.inr (by omega))]
    have e := h5.sent ((p.nch + 1) * p.k + i) (by omega)
    rw [show wiresAddr p + 24 * ((p.nch + 1) * p.k + i) =
      wiresAddr p + 24 * (p.nch + 1) * p.k + 24 * i by rw [Nat.mul_add, Nat.mul_assoc 24 (p.nch + 1) p.k]; omega] at e
    unfold eWires
    rw [Nat.div_add_mod]
    exact e
  · rw [q.pool, h5.pool, h4.pool, pool3, h2.pool, h1.pool]

/-- State immediately after the public rows in the finished production program. -/
noncomputable def publicState (p : Plan) (cap : ByteArray) (I : Bytes) : VSt :=
  runV (envOf p cap false) I ((mainSteps p cap false).take (steps p (circuitName p cap)).length) (initV I)

/-- All reads through the public section are known. Its challenge and public
evaluation use the transcript and statement of the actual input. -/
private theorem public_full (p : Plan) (hp : Front.Layout p) (cap : ByteArray) (I : Bytes) :
    Inputs p I (publicState p cap I) ∧ (publicState p cap I).ok ∧
    PubVals I (publicDigest p (circuitName p cap) I) (betaC p (circuitName p cap) I)
      (xiC (digCells p (circuitName p cap) I)) (pubAt p)
      (runV (envOf p cap false) I
        ((mainSteps p cap false).take (Front.steps p (circuitName p cap)).length) (initV I))
      (publicState p cap I) := by
  obtain ⟨tail, h⟩ := emitted p cap hp.2.2.1
  unfold publicState
  rw [beforePublic_prefix p cap hp.2.2.1, h, List.take_left]
  exact public_run p hp (circuitName p cap) (by simp only [circuitName, List.length_map, List.length_range])
    (envOf p cap false) I

theorem public_vals (p : Plan) (hp : Front.Layout p) (cap : ByteArray) (I : Bytes) :
    (publicState p cap I).ok ∧
    PubVals I (publicDigest p (circuitName p cap) I) (betaC p (circuitName p cap) I)
      (xiC (digCells p (circuitName p cap) I)) (pubAt p)
      (runV (envOf p cap false) I
        ((mainSteps p cap false).take (Front.steps p (circuitName p cap)).length) (initV I))
      (publicState p cap I) :=
  (public_full p hp cap I).2

theorem public_inputs (p : Plan) (hp : Front.Layout p) (cap : ByteArray) (I : Bytes) :
    Inputs p I (publicState p cap I) :=
  (public_full p hp cap I).1

/-- The two words used by the ensuing combined claim, with the exact coins
of the five checks. -/
theorem public_evaluation (p : Plan) (hp : Front.Layout p) (cap : ByteArray) (I : Bytes) :
    let c := Front.coins p (circuitName p cap) I
    (publicState p cap I).elts (pubAt p) = some c.gamma ∧
    (publicState p cap I).elts (pubAt p + 504) = some (Dsig.LastProof.pubE c.beta c.xi (pubOf (stmtOf I))) := by
  have h := (public_vals p hp cap I).2
  exact ⟨h.gamma, h.pub⟩

/-- Substituting any different statement evaluation in this run is impossible.
Both evaluations use the coins derived from the original bytes. -/
#tooth changed_statement : ∀ (p : Plan), Front.Layout p → ∀ (cap : ByteArray) (I : Bytes) (alt : List Nat),
    let c := Front.coins p (circuitName p cap) I
    Dsig.LastProof.pubE c.beta c.xi (pubOf alt) ≠ Dsig.LastProof.pubE c.beta c.xi (pubOf (stmtOf I)) →
    (publicState p cap I).elts (pubAt p + 504) ≠ some (Dsig.LastProof.pubE c.beta c.xi (pubOf alt)) := by
  intro p hp cap I alt
  dsimp only
  intro hne h
  exact hne (Option.some.inj (h.symm.trans (public_evaluation p hp cap I).2))

/-- All three uncut plans satisfy the actual address inequalities. -/
theorem single_layout (p : Plan) (hp : p ∈ [plan6, plan7, plan8]) : Front.Layout p := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> unfold Front.Layout <;> decide +kernel

open Trjitt Trjitt.Sbpf

section execution

attribute [local irreducible] runV mainSteps

/-- A successful run of the assembled verifier for plans 6, 7 or 8.
Only the separate opening and remaining read obligations are assumed for the proof data. -/
theorem one_call_accepts (p : Plan) (hp : p ∈ [plan6, plan7, plan8]) (cap : ByteArray)
    {out : Assembled} (ha : assemble (verifier p cap).functions (verifier p cap).data = .ok out)
    {vm v : VmState} {s : St} (R : VRel vm s) (hro : vm.mem.rodata.data = out.image.rodata)
    (hpc : vm.pc = 0) (hfr : vm.frames = #[])
    (hfp1 : 0x200000000 ≤ (vm.getReg fp).toNat) (hfp2 : (vm.getReg fp).toNat ≤ 0x200000000 + 4096 * 64)
    {k : Nat} (hrun : runFuel out.prog (Refine.asmHandler (.ofProgram out.prog)) k vm = .halt .ok v)
    (T : Nat → Ext) :
    Front.Opened p (circuitName p cap) s.mem.byte T →
    (runV (envOf p cap false) s.mem.byte (mainSteps p cap false) (initV s.mem.byte)).ok →
    Installed cap s.mem.byte ∧ Dsig.LastProof.AcceptsH p.k p.nch (pubOf (stmtOf s.mem.byte)) p.cols T
      (Front.coins p (circuitName p cap) s.mem.byte) (Front.sent p (circuitName p cap) s.mem.byte) := by
  intro ho hok
  obtain ⟨image, facts⟩ := verifier_accepts p cap (plans_one cap p hp) ha R hro hpc hfr hfp1 hfp2 hrun hok
  exact ⟨image, accepts p (single_layout p hp) cap s.mem.byte T ho facts⟩

/-- Recorded machine executions of the cut programs (9, 10, 17 and 18).
The emitted function table supplies every step contract. -/
theorem recorded_accepts {p : Plan} {cap : ByteArray} {a : MachineCalls.Image p cap}
    {calls : List (MachineCalls.Call a.out)} {I state : Bytes} {base : UInt64}
    (runs : MachineCalls.Recorded a calls I state base)
    (load : ∀ x ∈ calls, x.vm.mem.rodata.data = a.out.image.rodata) (T : Nat → Ext) :
    Front.Opened p (circuitName p cap) I T →
    (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok →
    Installed cap I ∧ (∀ x ∈ calls, Installed cap x.entry.mem.byte) ∧
    calls.length = p.cuts.length + 1 ∧ get64 state base = 2 ∧
    (∀ j, j < statementWords → get64 state (base + adr (saidAt + 8*j)) = get64 I (adr (statementAt + 8*j))) ∧
    Dsig.LastProof.AcceptsH p.k p.nch (pubOf (stmtOf I)) p.cols T
      (Front.coins p (circuitName p cap) I) (Front.sent p (circuitName p cap) I) := by
  intro ho hok
  obtain ⟨image, facts⟩ := runs.accepts_installed load hok
  exact ⟨image, (runs.installed load).2, runs.count, runs.checked.1, runs.checked.2,
    accepts p (Front.dimensions p a.plan) cap I T ho facts⟩

end execution

#assert_std_axioms SolanaLift.LastProof.Sections.public_inputs
  SolanaLift.LastProof.Sections.public_vals SolanaLift.LastProof.Sections.public_evaluation
  SolanaLift.LastProof.Sections.single_layout SolanaLift.LastProof.Sections.one_call_accepts
  SolanaLift.LastProof.Sections.recorded_accepts SolanaLift.LastProof.Sections.changed_statement

#assert_std_axioms SolanaLift.LastProof.Sections.generated_prefix
  SolanaLift.LastProof.Sections.emitted SolanaLift.LastProof.Sections.supported
  SolanaLift.LastProof.Sections.beforePublic_prefix SolanaLift.LastProof.Sections.accepts
  SolanaLift.LastProof.Sections.cells_prefix SolanaLift.LastProof.Sections.cells_emitted
  SolanaLift.LastProof.Sections.public_word SolanaLift.LastProof.Sections.hash_installed SolanaLift.LastProof.Sections.wrong_hash_index

end SolanaLift.LastProof.Sections
