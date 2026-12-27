-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.RunState
import PanZk.Zkvm.SolanaSquaredBook.CrossRootPanelQueries
import PanZk.Zkvm.MarketEvidence

/-! # Reading a settled root

A ledger record and a done marker use the same sparse tree reader. A marker
has the two-block encoding of a set member. A market additionally follows
the given left and right turns beneath one block of the record.
-/

namespace PanZk.Zkvm.SolanaSquared.Book
set_option autoImplicit false
variable {H : Comp} {Q : Asked} {log : Queries}

theorem recorded_tree {n : Nat} {f : Nat → Dg} (checked : recordedAll log (treeInputs H n f) = true) :
    let D : Asked := fun a b => (a,b) ∈ log
    TreeIn H D n f ∧ ∀ i, i < 2 ^ n → ∃ sibs : List Dg, sibs.length = n ∧ Path H D sibs i (f i) (treeRoot H n f) := by
  intro D
  have tree := (covers_of_recordedAll checked).tree
  exact ⟨tree, fun i hi => path_in _ _ _ hi tree⟩

def checkLevels (H : Comp) (log : Queries) (i : Nat) (v : Dg) : Nat → List (List Dg) → Bool
  | _, [] => false
  | q, [s] => s.length == 32 && recordedAll log (CrossRoot.climbInputs H s (digit q (placeOf H i)) v)
  | q, s :: t :: l =>
    let u := climbs H i v (q + 1) (t :: l)
    s.length == 32 && (log.contains (Dg.zero, u) &&
      (recordedAll log (CrossRoot.climbInputs H s (digit q (placeOf H i)) (H Dg.zero u)) &&
        checkLevels H log i v (q + 1) (t :: l)))

private theorem climb_recorded (incl : ∀ a b, (a,b) ∈ log → Q a b) : ∀ {s i x},
    recordedAll log (CrossRoot.climbInputs H s i x) = true → ClimbIn H Q s i x
  | [], _, _, _ => trivial
  | a :: s, i, x, ok => by
    by_cases b : i % 2 = 1 <;>
      simp only [CrossRoot.climbInputs, ClimbIn, b, ↓reduceIte, recordedAll, List.all_cons,
        Bool.and_eq_true, List.contains_iff_mem] at ok ⊢ <;>
      exact ⟨incl _ _ ok.1, climb_recorded incl (s := s) (i := i / 2) ok.2⟩

theorem levels_of_check (incl : ∀ a b, (a,b) ∈ log → Q a b) {i : Nat} {v : Dg} :
    ∀ {q l}, checkLevels H log i v q l = true → ClimbsIn H Q i v q l
  | _, [], h => by cases h
  | _, [_], h => by
    simp only [checkLevels, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, climb_recorded incl h.2⟩
  | q, _ :: t :: l, h => by
    simp only [checkLevels, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    exact ⟨h.1, incl _ _ h.2.1, climb_recorded incl h.2.2.1, levels_of_check incl (q := q+1) (l := t :: l) h.2.2.2⟩

def headerInputs (H : Comp) (acc done x reg y : Dg) : Queries :=
  chainInputs H Dg.zero [acc, done, x] ++ chainInputs H Dg.zero [chain H [acc, done, x], reg, y]

def checkDone (H : Comp) (log : Queries) (root tx acc x reg y : Dg) (siblings : List (List Dg)) : Bool :=
  let leaf := chain H [tx, Dg.zero]
  let done := climbs H (slotOf tx) leaf 0 siblings
  checkLevels H log (slotOf tx) leaf 0 siblings &&
    (recordedAll log (chainInputs H Dg.zero [tx, Dg.zero] ++ headerInputs H acc done x reg y) &&
      root == chain H [chain H [acc, done, x], reg, y])

theorem done_of_check (incl : ∀ a b, (a,b) ∈ log → Q a b) {root tx acc x reg y : Dg} {siblings : List (List Dg)}
    (ok : checkDone H log root tx acc x reg y siblings = true) : DoneUnder H Q root tx := by
  simp only [checkDone, Bool.and_eq_true, beq_iff_eq] at ok
  let done := climbs H (slotOf tx) (chain H [tx, Dg.zero]) 0 siblings
  have cov : Covers Q (chainInputs H Dg.zero [tx, Dg.zero] ++ headerInputs H acc done x reg y) :=
    fun a b m => incl a b (covers_of_recordedAll ok.2.1 a b m)
  have found : FoundIn H Q (slotOf tx) (chain H [tx, Dg.zero]) done := climbs_found (levels_of_check incl ok.1)
  exact ⟨acc, done, reg, x, y, ⟨cov.split.1.chain, done, found.put⟩, cov.split.2.split.1.chain, cov.split.2.split.2.chain, ok.2.2⟩

theorem checked_done {s : L2State} (g : Good s) (reg : checkRegisteredMints H s = true)
    {m pay acc x registry y : Dg} {siblings : List (List Dg)} {keys : List Dg}
    (tx : recordedAll log (chainInputs H Dg.zero (H m pay :: keys)) = true)
    (ok : checkDone H log (rootOf H s) (chain H (H m pay :: keys)) acc x registry y siblings = true) :
    Broken H (withState H s (fun a b => (a,b) ∈ log)) ∨ wide (chain H (H m pay :: keys)) ∈ s.done := by
  have k := checked_state (fun a b => (a,b) ∈ log) g reg
  exact ran_true (m := m) (pay := pay) (ks := keys) g k.within k.root rfl rfl (Covers.chain fun a b m => .inr (covers_of_recordedAll tx a b m))
    (done_of_check (fun _ _ h => .inr h) ok)

namespace MarketEvidence

def along (H : Comp) (y : Dg) : List (Bool × Dg) → Dg × Queries
  | [] => (y, [])
  | (r,s) :: w =>
    let p := along H y w
    if r then (H s p.1, (s,p.1) :: p.2) else (H p.1 s, (p.1,s) :: p.2)

theorem down_along {y : Dg} : ∀ {w}, Covers Q (along H y w).2 → Down H Q (along H y w).1 w y
  | [], _ => rfl
  | (r,s) :: w, h => by
    cases r <;> simp only [along, Down, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;>
      exact ⟨(along H y w).1, ⟨h _ _ List.mem_cons_self, rfl⟩,
        down_along (w := w) fun _ _ m => h _ _ (List.mem_cons_of_mem _ m)⟩

def checkReading (H : Comp) (log : Queries) (p : Page) (root k : Dg) (block : Nat)
    (way : List Bool) (w : List (Bool × Dg)) (y : Dg) : Bool :=
  decide (2 ≤ p.record.length) && (p.record.head? == some k) && (p.root H == root) &&
    (p.record[block]? == some (along H y w).1) && (w.map Prod.fst == way) &&
    checkLevels H log p.place (chain H p.record) 0 p.siblings &&
    recordedAll log (chainInputs H Dg.zero p.record ++
      (headerInputs H (p.accounts H) p.done p.counts p.registry p.sums ++ (along H y w).2))

theorem reading_of_check {p : Page} {root k y : Dg} {block : Nat} {way : List Bool} {w : List (Bool × Dg)}
    (ok : checkReading H log p root k block way w y = true) :
    Reading H (fun a b => (a,b) ∈ log) root k block way y := by
  simp only [checkReading, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨two, head⟩, top⟩, atBlock⟩, dirs⟩, levels⟩, hash⟩ := ok
  have cov := covers_of_recordedAll hash
  have page : p.Shows H (fun a b => (a,b) ∈ log) root :=
    ⟨two, ⟨cov.split.1.chain, levels_of_check (fun _ _ h => h) levels,
      cov.split.2.split.1.split.1.chain, cov.split.2.split.1.split.2.chain⟩, top⟩
  have place : p.place = slotOf k := by
    unfold Page.place
    cases e : p.record with
    | nil => rw [e] at head; cases head
    | cons a l => rw [e] at head; cases head; rfl
  exact ⟨p.record, _, w, head, place ▸ page.opens, atBlock, dirs, down_along cov.split.2.split.2⟩

theorem evidence_of_check {S : Roots} {inst time block : Nat} {p : Page} {k y : Dg} {way : List Bool} {w : List (Bool × Dg)}
    (held : S inst time = some (p.root H)) (ok : checkReading H log p (p.root H) k block way w y = true) :
    Evidence H (fun a b => (a,b) ∈ log) S (.ledger inst k.nat block way) time y.nat :=
  ⟨_, k, y, held, rfl, reading_of_check ok, rfl⟩

theorem checked_prices_agree {S : Roots} {inst time block : Nat} {p p' : Page} {k y y' : Dg}
    {way : List Bool} {w w' : List (Bool × Dg)} (nb : ¬ Broken H (fun a b => (a,b) ∈ log))
    (held : S inst time = some (p.root H)) (ok : checkReading H log p (p.root H) k block way w y = true)
    (held' : S inst time = some (p'.root H)) (ok' : checkReading H log p' (p'.root H) k block way w' y' = true) :
    y.nat = y'.nat :=
  evidence_unique nb _ _ _ _ (evidence_of_check held ok) (evidence_of_check held' ok')

end MarketEvidence

#assert_std_axioms recorded_tree levels_of_check done_of_check checked_done MarketEvidence.down_along
  MarketEvidence.reading_of_check MarketEvidence.evidence_of_check MarketEvidence.checked_prices_agree

end PanZk.Zkvm.SolanaSquared.Book
