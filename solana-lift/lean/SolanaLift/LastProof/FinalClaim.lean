-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.ProofInput

/-!
# The final comparison in the emitted verifier

Track the three allocated rooms that take part in the last multiplication
and equality check. The closing loops may append steps of their own before
that comparison. They leave the program's tracing flag unchanged.
-/

namespace SolanaLift.LastProof.Sections

open SolanaLift.Asm
open Front (start claim rowN hashN readN wireN rd ws)
open Dsig.LastProof.Ext Dsig.Piop RowsSpec
open OpenSpec (layOf sentAt openRooms)

set_option autoImplicit false

namespace EndCheck

def production (b : Build) : Prop := b.marks = false

theorem keep_put {s : Step} : KeepsG production (put s) := ⟨fun _ h => h⟩
theorem keep_room {n : Nat} : KeepsG production (room n) := ⟨fun _ h => h⟩
theorem keep_mark : KeepsG production mark := by
  unfold mark
  exact keeps_bind keeps_get fun _ => keeps_ite keep_put keeps_pure

theorem keep_inFunction {α : Type} {g : Gen α} (h : KeepsG production g) :
    KeepsG production (inFunction g) := ⟨fun b hb => h.run { b with steps := #[] } hb⟩

theorem keep_withRoomsAt {α : Type} {g : Gen α} {a n : Nat} (h : KeepsG production g) :
    KeepsG production (withRoomsAt a n g) := by
  refine ⟨fun b hb => ?_⟩
  have ht := h.run { b with next := a } hb
  unfold withRoomsAt
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases e : StateT.run g { b with next := a } with ⟨x, t⟩
  rw [e] at ht
  dsimp only
  split
  · exact ht
  · exact h.run b hb

open Lean Meta Elab Tactic in
/-- Follow the binds and loops of the weight calculation. -/
elab "keep_production_step" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  if t.isForall then evalTactic (← `(tactic| intro _)); return
  let some x := genOf t | throwError "expected KeepsG"
  let .const n _ := x.getAppFn | throwError "unknown generator action"
  if n == ``Bind.bind then evalTactic (← `(tactic| apply keeps_bind))
  else if n == ``Pure.pure then evalTactic (← `(tactic| exact keeps_pure))
  else if n == ``ite then evalTactic (← `(tactic| apply keeps_ite))
  else if n == ``ForIn.forIn then
    if (x.getArg! 1).isConstOf ``Std.Legacy.Range then evalTactic (← `(tactic| apply keeps_forIn_range))
    else evalTactic (← `(tactic| apply keeps_forIn_list))
  else if (← isMatcher n) then genMatch t x
  else
    let .str _ s := n | throwError "unknown action {n}"
    let rule := `SolanaLift.LastProof.Sections.EndCheck ++ Name.mkSimple ("keep_" ++ s)
    unless (← getEnv).contains rule do throwError "missing rule for {n}"
    evalTactic (← `(tactic| apply $(mkIdent rule)))

theorem keep_mulTo {d a b : Nat} : KeepsG production (mulTo d a b) := by unfold mulTo; repeat' keep_production_step
theorem keep_addTo {d a b : Nat} : KeepsG production (addTo d a b) := by unfold addTo; repeat' keep_production_step
theorem keep_subTo {d a b : Nat} : KeepsG production (subTo d a b) := by unfold subTo; repeat' keep_production_step
theorem keep_mulAddTo {d a b : Nat} : KeepsG production (mulAddTo d a b) := by unfold mulAddTo; repeat' keep_production_step
theorem keep_copyTo {d a : Nat} : KeepsG production (copyTo d a) := by unfold copyTo; repeat' keep_production_step
theorem keep_same {a b : Nat} : KeepsG production (same a b) := by unfold same; repeat' keep_production_step
theorem keep_constant {v : Nat} : KeepsG production (constant v) := by unfold constant; repeat' keep_production_step
theorem keep_fMulNew {a b : Nat} : KeepsG production (fMulNew a b) := by unfold fMulNew; repeat' keep_production_step
theorem keep_fSubNew {a b : Nat} : KeepsG production (fSubNew a b) := by unfold fSubNew; repeat' keep_production_step
theorem keep_eqOf {one a b count : Nat} : KeepsG production (eqOf one a b count) := by unfold eqOf; repeat' keep_production_step
theorem keep_eqPowersExt {one z xb count : Nat} : KeepsG production (eqPowersExt one z xb count) := by unfold eqPowersExt; repeat' keep_production_step
theorem keep_eqTableNew {x count : Nat} : KeepsG production (eqTableNew x count) := by unfold eqTableNew; repeat' keep_production_step
theorem keep_comb3New {b128 b256 x0 x1 x2 : Nat} : KeepsG production (comb3New b128 b256 x0 x1 x2) := by unfold comb3New; repeat' keep_production_step
theorem keep_dotNew {a b count : Nat} : KeepsG production (dotNew a b count) := by unfold dotNew; repeat' keep_production_step
theorem keep_shiftTo {p : Plan} {one naught f table amount count : Nat} : KeepsG production (shiftTo p one naught f table amount count) := by
  unfold shiftTo; repeat' keep_production_step
theorem keep_shiftTableG {one naught count : Nat} {a : Nat → Option Nat} {b : Nat → Nat} : KeepsG production (shiftTableG one naught count a b) := by
  unfold shiftTableG
  try dsimp only
  repeat' keep_production_step
theorem keep_hashWeightsG {p : Plan} {one naught gamma x xb blocks zh kappa : Nat} :
    KeepsG production (hashWeightsG p one naught gamma x xb blocks zh kappa) := by
  unfold hashWeightsG
  try dsimp only
  repeat' keep_production_step
theorem keep_closingG {p : Plan} {s : Begun} {o : Opened} {xb weight claim : Nat} : KeepsG production (closingG p s o xb weight claim) := by
  unfold closingG
  try dsimp only
  repeat' keep_production_step

def check (c s w : Nat) : List Step := [.op .mul s s w, .same s c, .poolEnd]

structure Finishes {α : Type} (tail : List Step) (g : Gen α) : Prop where
  run : ∀ b, production b → ∃ l, (g.run b).2.steps.toList = l ++ tail

theorem later {α β : Type} {tail : List Step} {g : Gen α} {f : α → Gen β}
    (h : KeepsG production g) (k : ∀ a, Finishes tail (f a)) : Finishes tail (g >>= f) :=
  ⟨fun b hb => (k _).run _ (h.run b hb)⟩

theorem closes {p : Plan} {a : Begun} {o : Opened} {xb w c : Nat} (hne : o.sent ≠ w) :
    Finishes (check c o.sent w) (closingG p a o xb w c) := by
  unfold closingG
  dsimp only
  apply later keep_room
  intro cubes
  apply later
  · repeat' keep_production_step
  intro _
  apply later
  · repeat' keep_production_step
  intro _
  unfold mulTo same
  rw [ite_eq_right hne]
  refine ⟨fun b _ => ⟨b.steps.toList, ?_⟩⟩
  change (((b.steps.push (.op .mul o.sent o.sent w)).push (.same o.sent c)).push .poolEnd).toList = _
  simp [check, Array.toList_push, List.append_assoc]

theorem finished {p : Plan} {a : Begun} {o : Opened} {xb w c : Nat} (hne : o.sent ≠ w) :
    Finishes (check c o.sent w) (do
      let last ← closingG p a o xb w c
      mark
      return (o.queries, last)) := by
  refine ⟨fun b hb => ?_⟩
  have hm := (keep_closingG (p := p) (s := a) (o := o) (xb := xb) (weight := w) (claim := c)).run b hb
  unfold production at hm
  rw [run_bind]
  rw [run_bind, mark_run, hm, ite_eq_right Bool.false_ne_true]
  exact (closes (p := p) (a := a) (xb := xb) (c := c) hne).run b hb

abbrev Rooms := Nat × Nat × Nat

/-- Relate an allocation prefix to the end of the inline program. -/
structure Leads {β : Type} (x : Gen Rooms) (y : Gen β) : Prop where
  run : ∀ b, production (x.run b).2 → (x.run b).1.2.1 ≠ (x.run b).1.2.2 →
    ∃ l, (y.run b).2.steps.toList = l ++ check (x.run b).1.1 (x.run b).1.2.1 (x.run b).1.2.2

theorem common {α γ : Type} {x : Gen α} {f : α → Gen Rooms} {g : α → Gen γ}
    (h : ∀ a, Leads (f a) (g a)) : Leads (x >>= f) (x >>= g) :=
  ⟨fun b => (h (x.run b).1).run (x.run b).2⟩

theorem nested {α β δ : Type} {x : Gen α}
    {f : α → Gen β} {k : β → Gen Rooms} {g : α → Gen δ}
    (h : ∀ a, Leads (f a >>= k) (g a)) : Leads ((x >>= f) >>= k) (x >>= g) :=
  ⟨fun b => (h (x.run b).1).run (x.run b).2⟩

theorem result {α γ : Type} {a : α} {f : α → Gen Rooms} {g : Gen γ}
    (h : Leads (f a) g) : Leads (pure a >>= f) g := ⟨fun b => h.run b⟩

theorem optional {α γ : Type} {c : Prop} [Decidable c]
    {x y : Gen α} {k : α → Gen Rooms} {u v : Gen γ}
    (hx : Leads (x >>= k) u) (hy : Leads (y >>= k) v) :
    Leads ((if c then x else y) >>= k) (if c then u else v) := by
  split
  · exact hx
  · exact hy

theorem finish {α : Type} {c s w : Nat} {g : Gen α}
    (h : s ≠ w → Finishes (check c s w) g) : Leads (pure (c, s, w)) g :=
  ⟨fun b hb hne => (h hne).run b hb⟩

def throughWeight (p : Plan) (name : List UInt64) (capAt : Nat) : Gen Rooms := do
  let (s, claim, _, t1) ← cellsPart p name
  mark
  let (xi, powers, _, b128, b256, r) ← rowsG p s proofAt claim
  mark
  let _ ← hashPart p s.one s.naught claim
  mark
  readsPart p proofAt claim (rd p)
  wiresPart p proofAt s.one claim r (ws p)
  let (gamma, pub) ← pubG xi powers b128 b256
  mark
  combineTo claim gamma (OpenSpec.claimAddrs p s.ood t1 (rowsEnd p) (ws p + 96)
    (wiresAddr p + 24 * (p.nch + 1) * p.k) pub (hvAddr p) (colAddr p))
  let o ← openingG p proofAt proofAt capAt claim
  cutAt p .opened
  mark
  let xb ← pairsG s.one o.x p.n
  let g ← room 13
  copyTo g s.one
  for i in [1:13] do mulTo (g + 24 * i) (g + 24 * (i - 1)) gamma
  let weight ← eqPowersExt s.one s.zeta xb p.n
  return (claim, o.sent, weight)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem leads (p : Plan) (name : List UInt64) (capAt : Nat) :
    Leads (throughWeight p name capAt) (mainG p name capAt) := by
  dsimp only [throughWeight, mainG, cellsPart, rowsG, hashPart, readsPart, wiresPart, pubG,
    OpenSpec.claimAddrs, rd, rowsEnd, ws, readsAddr, wiresAddr, colAddr, hvAddr, hashAddr, proofAt]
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
    with_reducible apply finish
    intro hne
    repeat' first
      | (with_reducible exact finished hne)
      | ((with_reducible apply later); rotate_left; intro)
    all_goals repeat' keep_production_step

/-- A run at a fixed cursor, through operations that allocate no rooms. -/
structure At (n : Nat) (b : Build) : Prop where
  next : b.next = n
  prod : b.marks = false
  bound : b.next ≤ b.top

theorem at_put {n : Nat} {s : Step} : KeepsG (At n) (put s) := by
  exact ⟨fun _ h => ⟨h.next, h.prod, h.bound⟩⟩

theorem at_cut {n : Nat} {p : Plan} {c : Cut} : KeepsG (At n) (cutAt p c) := by
  unfold cutAt
  exact keeps_ite ⟨fun _ h => ⟨h.next, h.prod, h.bound⟩⟩ keeps_pure

theorem at_mark {n : Nat} : KeepsG (At n) mark := by
  unfold mark
  exact keeps_bind keeps_get fun _ => keeps_ite at_put keeps_pure

theorem wp_flat {n : Nat} {b : Build} {g : Gen Unit} {Q : Unit → Build → Prop}
    (h : At n b) (k : KeepsG (At n) g) (post : ∀ b', At n b' → Q () b') : wpG g Q b :=
  post _ (k.run b h)

theorem at_room {n k : Nat} {b : Build} {Q : Nat → Build → Prop}
    (h : At n b) (post : ∀ b', At (n + 24 * k) b' → Q n b') : wpG (room k) Q b :=
  Makes.wpG (makes_room false n k) h.next h.prod h.bound fun b' g =>
    post b' ⟨by rw [g.next, h.next], g.marks.trans h.prod, below_top g⟩

def sent (p : Plan) : Nat := sentAt p (layOf p (pubAt p + 528))
def weight (p : Plan) : Nat := sent p + 24 + 24 * (2 * p.n) + 24 * 13

/-- The last table value occupies precisely the last room of the opening. -/
theorem open_next (p : Plan) : pubAt p + 528 + 24 * openRooms p = sent p + 24 := by
  unfold sent sentAt OpenSpec.roomOf layOf openRooms
  dsimp only
  omega

theorem after_open {p : Plan} {b : Build} {Q : Opened → Build → Prop}
    (h : At (pubAt p + 528) b)
    (post : ∀ o b', o.sent = sent p → At (sent p + 24) b' → Q o b') :
    wpG (openingG p proofAt proofAt rootTable.size claim) Q b := by
  let q := { p with cuts := [] }
  have g := OpenSpec.openingG_makes q proofAt proofAt rootTable.size claim (pubAt p + 528)
    (by intro i; rfl) (DropCuts.clearCuts b) h.next h.prod h.bound
  rw [DropCuts.same_open p proofAt proofAt rootTable.size claim b] at g
  have sn := congrArg Opened.sent g.1
  have hn := g.2.next
  have hm := g.2.marks
  have ht := below_top g.2
  let t := ((openingG p proofAt proofAt rootTable.size claim).run b).2
  change t.next = b.next + 24 * openRooms p at hn
  rw [h.next, open_next] at hn
  exact post _ t sn ⟨hn, hm.trans h.prod, ht⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem made (p : Plan) (name : List UInt64) (hk : p.nch ≤ 12) :
    wpG (throughWeight p name rootTable.size)
      (fun a b => a = (claim, sent p, weight p) ∧ production b)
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
  unfold throughWeight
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
  rw [wpG_bind]
  refine Makes.wpG (pubG_makes false _ _ _ _ (pubAt p)) n₅ (g₅.marks.trans m₄) (below_top g₅) fun b₆ g₆ => ?_
  have n₆ : b₆.next = pubAt p + 528 := by rw [g₆.next, n₅]
  have m₆ : b₆.marks = false := g₆.marks.trans (g₅.marks.trans m₄)
  dsimp only
  rw [wpG_bind, wpG_mark, m₆, ite_eq_right Bool.false_ne_true, wpG_bind]
  refine Makes.wpG (OpenSpec.claim_makes false (pubAt p + 528) p claim (pubAt p) _ _ _ _ _ _ _ _
    (by unfold claim; omega)) n₆ m₆ (below_top g₆) fun b₇ g₇ => ?_
  have n₇ : b₇.next = pubAt p + 528 := by rw [g₇.next, n₆]
  rw [wpG_bind]
  refine after_open (p := p) ⟨n₇, g₇.marks.trans m₆, below_top g₇⟩ fun o b₈ ho h₈ => ?_
  rw [wpG_bind]
  refine wp_flat h₈ at_cut fun b₉ h₉ => ?_
  rw [wpG_bind]
  refine wp_flat h₉ at_mark fun b₁₀ h₁₀ => ?_
  unfold pairsG
  rw [wpG_bind, wpG_bind]
  refine at_room h₁₀ fun b₁₁ h₁₁ => ?_
  rw [wpG_bind]
  refine wp_flat h₁₁ ?_ fun b₁₂ h₁₂ => ?_
  · apply keeps_forIn_range
    intro _ _
    exact keeps_bind at_put fun _ => keeps_bind at_put fun _ => keeps_pure
  rw [wpG_pure, wpG_bind]
  refine at_room h₁₂ fun b₁₃ h₁₃ => ?_
  rw [wpG_bind]
  refine wp_flat h₁₃ at_put fun b₁₄ h₁₄ => ?_
  rw [wpG_bind]
  refine wp_flat h₁₄ ?_ fun b₁₅ h₁₅ => ?_
  · apply keeps_forIn_range
    intro _ _
    unfold mulTo
    exact keeps_bind (keeps_ite at_put at_put) fun _ => keeps_pure
  rw [wpG_bind]
  refine Makes.wpG (OpenSpec.makes_eqPowersExt false (weight p) _ _ _ _
    (by intro i hi; unfold weight; omega)) h₁₅.next h₁₅.prod h₁₅.bound fun b₁₆ g₁₆ => ?_
  rw [wpG_pure]
  exact ⟨by rw [ho]; rfl, g₁₆.marks.trans h₁₅.prod⟩

def allocated (p : Plan) (cap : ByteArray) : Rooms :=
  ((throughWeight p (circuitName p cap) rootTable.size).run { marks := false, partsAt := fParts p }).1

theorem allocated_eq (p : Plan) (cap : ByteArray) (hk : p.nch ≤ 12) :
    allocated p cap = (claim, sent p, weight p) :=
  (made p (circuitName p cap) hk).1

theorem Leads.computed {β : Type} {x : Gen Rooms} {y : Gen β}
    {c s w : Nat} {b : Build} (h : Leads x y)
    (m : wpG x (fun a t => a = (c, s, w) ∧ production t) b) (hne : s ≠ w) :
    ∃ l, (y.run b).2.steps.toList = l ++ check c s w := by
  have t := h.run b m.2 (by rw [m.1]; exact hne)
  rw [m.1] at t
  exact t

theorem ending (p : Plan) (cap : ByteArray) (hk : p.nch ≤ 12) :
    ∃ l, mainSteps p cap false = l ++ check claim (sent p) (weight p) := by
  unfold mainSteps built
  exact (leads p (circuitName p cap) rootTable.size).computed
    (made p (circuitName p cap) hk) (by unfold weight; omega)

end EndCheck

/-- The step sequence before the final multiplication, equality and end-of-input check. -/
def beforeLast (p : Plan) (cap : ByteArray) : List Step :=
  let l := mainSteps p cap false
  l.take (l.length - 3)

/-- The value of the last table at the last point. -/
def sentAddr (p : Plan) (cap : ByteArray) : Nat := (EndCheck.allocated p cap).2.1

/-- The accumulator created by the weight calculation. -/
def weightAddr (p : Plan) (cap : ByteArray) : Nat := (EndCheck.allocated p cap).2.2

theorem sentAddr_eq (p : Plan) (cap : ByteArray) (hp : Front.Layout p) :
    sentAddr p cap = sentAt p (layOf p (pubAt p + 528)) := by
  unfold sentAddr
  rw [EndCheck.allocated_eq p cap hp.2.2.1]
  rfl

theorem weightAddr_eq (p : Plan) (cap : ByteArray) (hp : Front.Layout p) :
    weightAddr p cap = sentAddr p cap + 24 + 24 * (2 * p.n) + 24 * 13 := by
  unfold weightAddr sentAddr
  rw [EndCheck.allocated_eq p cap hp.2.2.1]
  rfl

/-- The table, accumulated weight and original claim occupy distinct rooms. -/
theorem last_separated (p : Plan) (cap : ByteArray) (hp : Front.Layout p) :
    claim + 24 ≤ sentAddr p cap ∧ sentAddr p cap + 24 ≤ weightAddr p cap := by
  rw [weightAddr_eq p cap hp, sentAddr_eq p cap hp]
  have h : claim + 24 ≤ pubAt p := by
    unfold claim pubAt wireN readN hashN rowN cellsRooms Plan.n
    omega
  unfold sentAt OpenSpec.roomOf layOf
  dsimp only
  omega

/-- The final check of the actual verifier, including the account-length check. -/
theorem last_suffix (p : Plan) (cap : ByteArray) (hp : Front.Layout p) :
    mainSteps p cap false = beforeLast p cap ++ [.op .mul (sentAddr p cap) (sentAddr p cap) (weightAddr p cap),
      .same (sentAddr p cap) claim, .poolEnd] ∧ SepN claim (sentAddr p cap) := by
  refine ⟨?_, .inl (last_separated p cap hp).1⟩
  obtain ⟨l, h⟩ := EndCheck.ending p cap hp.2.2.1
  unfold sentAddr weightAddr beforeLast
  rw [EndCheck.allocated_eq p cap hp.2.2.1, h]
  simp only [List.length_append, EndCheck.check, List.length_cons, List.length_nil, Nat.add_sub_cancel, List.take_left]

private theorem check_inj {l r : List Step} {s w c x y z : Nat}
    (e : l ++ [.op .mul s s w, .same s c, .poolEnd] = r ++ [.op .mul x x y, .same x z, .poolEnd]) :
    s = x ∧ w = y ∧ c = z := by
  have tail := List.append_inj_right' e rfl
  have mul := Step.op.inj (List.cons.inj tail).1
  have cmp := Step.same.inj (List.cons.inj (List.cons.inj tail).2).1
  exact ⟨mul.2.1, mul.2.2.2, cmp.2⟩

attribute [local irreducible] mainSteps beforeLast sentAddr weightAddr

/-- Even allowing an arbitrary earlier sequence, changing one of the
three final rooms is incompatible with the emitted checker. -/
#tooth wrong_final_room : ∀ (p : Plan) (cap : ByteArray), Front.Layout p → ∀ (l : List Step) (s w c : Nat),
    ¬ (s = sentAddr p cap ∧ w = weightAddr p cap ∧ c = claim) →
    mainSteps p cap false ≠ l ++ [.op .mul s s w, .same s c, .poolEnd] := by
  intro p cap hp l s w c different h
  exact different (check_inj (h.symm.trans (last_suffix p cap hp).1))

#assert_std_axioms SolanaLift.LastProof.Sections.wrong_final_room
  SolanaLift.LastProof.Sections.last_suffix SolanaLift.LastProof.Sections.last_separated
  SolanaLift.LastProof.Sections.sentAddr_eq SolanaLift.LastProof.Sections.weightAddr_eq

end SolanaLift.LastProof.Sections
