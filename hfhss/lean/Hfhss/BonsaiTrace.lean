import Std

/-!
# Disputing a committed whole-prefix computation

Specification of `issue`, `edge`, `locate` and `referee` in
`dreggference/crates/dreggference-node/examples/sparse_audit.rs`.
An authenticated plan and decoded pins are inputs. The state is a whole
residual stream. A layer starts at position zero with empty internal state.
`step` uses the original sequence of passes, `batch` one teacher-forced pass.
Both are functions on well-formed states where arithmetic succeeds.
A missing or malformed opening has no verdict. Neither a Rust refinement,
BLAKE3 collision resistance nor authentication is assumed as an axiom.
-/
namespace Hfhss.BonsaiTrace

structure Plan (n k : Nat) (State Token Hash : Type) where
  /-- Fixed prompt followed by the proposed answer without its last token. -/
  embed : (Fin k → Token) → State
  step : Fin n → State → State
  batch : Fin n → State → State
  boundary : Fin (n+1) → State → Hash
  /-- Selected tokens and digest of the exact logit rows, in order. -/
  head : State → (Fin k → Token) × Hash

structure Pins (n k : Nat) (Token Hash : Type) where
  answer : Fin k → Token
  layers : Fin (n+1) → Hash
  logits : Hash

variable {n k : Nat} {S T H : Type} (M : Plan n k S T H) (p : Pins n k T H)

def replay (a : Fin k → T) : Fin (n+1) → S :=
  Fin.induction (motive := fun _ => S) (M.embed a) M.step

@[simp] theorem replay_zero (a : Fin k → T) : replay M a 0 = M.embed a := by
  simp [replay]

@[simp] theorem replay_succ (a : Fin k → T) (i : Fin n) :
    replay M a i.succ = M.step i (replay M a i.castSucc) := by
  simp [replay]

def Matches (j : Fin (n+1)) : Prop :=
  M.boundary j (replay M p.answer j) = p.layers j

def Readout (x : S) : Prop :=
  (∀ j, (M.head x).1 j = p.answer j) ∧ (M.head x).2 = p.logits

def Exact : Prop :=
  (∀ j, Matches M p j) ∧ Readout M p (replay M p.answer (Fin.last n))

/-- Only compare the supplied opening with the referee's canonical value at
the same index. No injectivity condition on the entire hash domain. -/
def Binds (j : Fin (n+1)) (x : S) : Prop :=
  M.boundary j x = p.layers j → Matches M p j → x = replay M p.answer j

variable [DecidableEq H]

def referee (i : Fin n) (input : Option S) : Option Bool := do
  let x ← input
  if M.boundary i.castSucc x = p.layers i.castSucc then
    some (decide (M.boundary i.succ (M.step i x) = p.layers i.succ))
  else none

theorem no_verdict (i : Fin n) (input : Option S) :
    referee M p i input = none ↔
      ∀ x, input = some x → M.boundary i.castSucc x ≠ p.layers i.castSucc := by
  cases input <;> simp [referee]

theorem referee_pass (i : Fin n) (x : S) :
    referee M p i (some x) = some true ↔
      M.boundary i.castSucc x = p.layers i.castSucc ∧
      M.boundary i.succ (M.step i x) = p.layers i.succ := by
  by_cases h : M.boundary i.castSucc x = p.layers i.castSucc <;> simp [referee, h]

theorem referee_fail (i : Fin n) (x : S) :
    referee M p i (some x) = some false ↔
      M.boundary i.castSucc x = p.layers i.castSucc ∧
      M.boundary i.succ (M.step i x) ≠ p.layers i.succ := by
  by_cases h : M.boundary i.castSucc x = p.layers i.castSucc <;> simp [referee, h]

/-- An honest record cannot be refuted except by giving another preimage
of a boundary that was actually compared. -/
theorem failed_exact_collision (h : Exact M p) (i : Fin n) (x : S)
    (bad : referee M p i (some x) = some false) :
    x ≠ replay M p.answer i.castSucc ∧
    M.boundary i.castSucc x = M.boundary i.castSucc (replay M p.answer i.castSucc) := by
  obtain ⟨hp, hn⟩ := (referee_fail M p i x).mp bad
  refine ⟨?_, hp.trans (h.1 i.castSucc).symm⟩
  intro eq
  apply hn
  rw [eq, ← replay_succ]
  exact h.1 i.succ

def AllChecks (opened : Fin (n+1) → S) : Prop :=
  Matches M p 0 ∧
  M.boundary (Fin.last n) (opened (Fin.last n)) = p.layers (Fin.last n) ∧
  Readout M p (opened (Fin.last n)) ∧
  ∀ i, referee M p i (some (opened i.castSucc)) = some true

/-- Accepting all edges, the embedding, final boundary, logit digest and
every draw characterizes full replay given locally binding openings. -/
theorem all_checks_iff_exact (opened : Fin (n+1) → S)
    (bind : ∀ j, Binds M p j (opened j)) :
    AllChecks M p opened ↔ Exact M p ∧ ∀ j, opened j = replay M p.answer j := by
  constructor
  · rintro ⟨zero, last, head, checks⟩
    have good : ∀ j, Matches M p j := by
      refine Fin.induction zero ?_
      intro i prev
      obtain ⟨ha, hb⟩ := (referee_pass M p i _).mp (checks i)
      rw [bind i.castSucc ha prev, ← replay_succ] at hb
      exact hb
    have eq : ∀ j, opened j = replay M p.answer j := by
      intro j
      refine Fin.lastCases (bind _ last (good _)) ?_ j
      intro i
      exact bind _ ((referee_pass M p i _).mp (checks i)).1 (good _)
    rw [eq] at head
    exact ⟨⟨good, head⟩, eq⟩
  · rintro ⟨⟨good, head⟩, eq⟩
    simp only [AllChecks, eq]
    refine ⟨good 0, good _, head, ?_⟩
    intro i
    apply (referee_pass M p i _).mpr
    exact ⟨good _, by rw [← replay_succ]; exact good _⟩

private def firstBad (f : Fin n → Bool) : Option (Fin n) :=
  let j := (List.finRange n).findIdx f
  if h : j < n then some ⟨j, h⟩ else none

private theorem firstBad_none (f : Fin n → Bool) (h : firstBad f = none) :
    ∀ i, f i = false := by
  intro i
  cases hfi : f i with
  | false => rfl
  | true =>
    have lt := List.findIdx_lt_length_of_exists ⟨i, List.mem_finRange i, hfi⟩
    rw [List.length_finRange] at lt
    simp [firstBad, lt] at h

private theorem firstBad_some (f : Fin n → Bool) (i : Fin n) (h : firstBad f = some i) :
    f i = true ∧ ∀ j, j < i → f j = false := by
  unfold firstBad at h
  dsimp only at h
  split at h
  · rename_i lt
    cases Option.some.inj h
    constructor
    · have hlen : (List.finRange n).findIdx f < (List.finRange n).length := by
        simpa using lt
      have hf := List.findIdx_getElem (w := hlen)
      simpa [List.getElem_finRange] using hf
    · intro j hj
      have hf := List.not_of_lt_findIdx (xs := List.finRange n) (p := f) (i := j.val) hj
      simpa [List.getElem_finRange] using hf
  · contradiction

/-- Only a comparison on reachable states is needed for completeness.
The disputed step is individually checked even if this condition fails. -/
def BatchAgrees : Prop :=
  ∀ i : Fin n, M.batch i (replay M p.answer i.castSucc) =
    M.step i (replay M p.answer i.castSucc)

def fast : Fin (n+1) → S :=
  Fin.induction (motive := fun _ => S) (M.embed p.answer) M.batch

omit [DecidableEq H] in
theorem fast_eq (agree : BatchAgrees M p) : fast M p = replay M p.answer := by
  funext j
  induction j using Fin.induction with
  | zero => simp [fast]
  | succ i prev =>
    simp only [fast, Fin.induction_succ] at prev ⊢
    rw [prev, replay_succ, agree]

inductive Finding (n : Nat) (S : Type) where
  | embedding
  | disputed (i : Fin n) (input : S)
  | inconclusive
  | readout
  | pass
  deriving DecidableEq, Repr

/-- Compute a witness from the pins and plan alone. The local referee's
pass on the disputed transition prevents blaming a provider solely
because the batch implementation disagreed there. -/
def locate [DecidableEq T] : Finding n S :=
  if M.boundary 0 (M.embed p.answer) ≠ p.layers 0 then .embedding
  else
    match firstBad (fun i : Fin n =>
        decide (M.boundary i.succ (fast M p i.succ) ≠ p.layers i.succ)) with
    | some i =>
      let x := fast M p i.castSucc
      if referee M p i (some x) = some false then .disputed i x else .inconclusive
    | none =>
      let (tokens, digest) := M.head (fast M p (Fin.last n))
      if (∀ j, tokens j = p.answer j) ∧ digest = p.logits then .pass else .readout

theorem locate_disputed [DecidableEq T] (i : Fin n) (x : S)
    (h : locate M p = .disputed i x) : referee M p i (some x) = some false := by
  unfold locate at h
  split at h
  · contradiction
  split at h
  · dsimp only at h
    split at h
    · cases h
      assumption
    · contradiction
  · dsimp only at h
    split at h <;> contradiction

def FirstError (i : Fin n) : Prop :=
  (∀ j : Fin (n+1), j.val ≤ i.val → Matches M p j) ∧ ¬ Matches M p i.succ

/-- Completeness for a provider who commits a bad transition anywhere in
the chain. Checks of endpoints remain separate from disputes over layers. -/
def Correct : Finding n S → Prop
  | .embedding => ¬ Matches M p 0
  | .disputed i x => FirstError M p i ∧ x = replay M p.answer i.castSucc ∧
                      referee M p i (some x) = some false
  | .inconclusive => False
  | .readout => (∀ j, Matches M p j) ∧ ¬ Readout M p (replay M p.answer (Fin.last n))
  | .pass => Exact M p

theorem locate_correct [DecidableEq T] (agree : BatchAgrees M p) :
    Correct M p (locate M p) := by
  unfold locate
  rw [fast_eq M p agree]
  split
  · rename_i h
    simpa [Correct, Matches] using h
  rename_i h0
  have zero : Matches M p 0 := by simpa [Matches] using h0
  split
  · rename_i i h
    obtain ⟨hit, before⟩ := firstBad_some _ i h
    have bad : ¬ Matches M p i.succ := by simpa [Matches] using hit
    have prev : ∀ j : Fin (n+1), j.val ≤ i.val → Matches M p j := by
      intro j
      cases j using Fin.cases with
      | zero => exact fun _ => zero
      | succ j =>
        intro le
        have lt : j < i := Fin.lt_def.mpr le
        simpa [Matches] using before j lt
    have ref : referee M p i (some (replay M p.answer i.castSucc)) = some false := by
      apply (referee_fail M p i _).mpr
      exact ⟨prev i.castSucc (Nat.le_refl _), by rw [← replay_succ]; exact bad⟩
    dsimp only
    rw [ite_eq_left ref]
    exact ⟨⟨prev, bad⟩, rfl, ref⟩
  · rename_i h
    have all : ∀ j, Matches M p j := by
      intro j
      cases j using Fin.cases with
      | zero => exact zero
      | succ j => simpa [Matches] using firstBad_none _ h j
    dsimp only
    split
    · exact ⟨all, by assumption⟩
    · exact ⟨all, by assumption⟩

theorem locate_pass_iff [DecidableEq T] (agree : BatchAgrees M p) :
    locate M p = .pass ↔ Exact M p := by
  have h := locate_correct M p agree
  constructor
  · intro eq
    rw [eq] at h
    exact h
  · intro good
    cases eq : locate M p with
    | pass => rfl
    | embedding =>
      rw [eq] at h
      exact False.elim (h (good.1 0))
    | readout =>
      rw [eq] at h
      exact False.elim (h.2 good.2)
    | inconclusive =>
      rw [eq] at h
      exact False.elim h
    | disputed i x =>
      rw [eq] at h
      exact False.elim (h.1.2 (good.1 i.succ))

/-- After matching the embedding, a challenger finding a mismatched boundary
can refute a specific edge even if a provider withholds every opening.
No assumption is made about the final state or answer. -/
theorem dispute_exists [DecidableEq T] (agree : BatchAgrees M p)
    (start : Matches M p 0)
    (reject : ¬ ∀ j, Matches M p j) :
    ∃ i, FirstError M p i ∧
      locate M p = .disputed i (replay M p.answer i.castSucc) ∧
      referee M p i (some (replay M p.answer i.castSucc)) = some false := by
  have h := locate_correct M p agree
  cases eq : locate M p <;> rw [eq] at h
  · exact False.elim (h start)
  · rename_i i x
    obtain ⟨first, rfl, bad⟩ := h
    exact ⟨i, first, rfl, bad⟩
  · exact False.elim h
  · exact False.elim (reject h.1)
  · exact False.elim (reject h.1)

/-- Merely being a fixed point of a teacher-forced model is insufficient.
Earlier draws must be unaffected by every later part of the claim. -/
def Causal : Prop :=
  ∀ (a b : Fin k → T) (i : Fin k), (∀ j, j < i → a j = b j) →
    (M.head (replay M a (Fin.last n))).1 i = (M.head (replay M b (Fin.last n))).1 i

omit [DecidableEq H] in
theorem exact_unique_answer (q : Pins n k T H) (causal : Causal M)
    (hp : Exact M p) (hq : Exact M q) : p.answer = q.answer := by
  funext i
  have each : ∀ t : Nat, ∀ j : Fin k, j.val = t → p.answer j = q.answer j := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro j eq
      have prev : ∀ l, l < j → p.answer l = q.answer l := by
        intro l lt
        exact ih l.val (eq ▸ Fin.lt_def.mp lt) l rfl
      exact (hp.2.1 j).symm.trans ((causal _ _ j prev).trans (hq.2.1 j))
  exact each i.val i rfl

/-- Combine the original-schedule audit with a separately known honest
answer, e.g. one obtained by sequential generation. -/
theorem accepted_answer [DecidableEq T] (q : Pins n k T H)
    (agree : BatchAgrees M p) (causal : Causal M) (hq : Exact M q)
    (accepted : locate M p = .pass) : p.answer = q.answer :=
  exact_unique_answer M p q causal ((locate_pass_iff M p agree).mp accepted) hq

namespace Controls

/-- A 64-edge trace changing state at edge 37 and continuing correctly
thereafter. The ordinal and width of the answer are the fixture's.
The arithmetic is a miniature, so no model weights enter this proof. -/
def toy : Plan 64 5 Nat Nat Nat where
  embed := fun _ => 0
  step := fun _ x => x
  batch := fun _ x => x
  boundary := fun _ x => x
  head := fun x => (fun _ => 7, x)

def correct : Pins 64 5 Nat Nat where
  answer := fun _ => 7
  layers := fun _ => 0
  logits := 0

def substituted : Pins 64 5 Nat Nat :=
  { correct with layers := fun i => if i.val ≤ 37 then 0 else 1, logits := 1 }

theorem miniature_agrees (r : Pins 64 5 Nat Nat) : BatchAgrees toy r :=
  fun _ => rfl

theorem miniature_causal : Causal toy := fun _ _ _ _ => rfl

theorem miniature_binding (r : Pins 64 5 Nat Nat) (j : Fin 65) (x : Nat) :
    Binds toy r j x := fun h1 h2 => h1.trans (Eq.symm h2)

set_option maxRecDepth 4096 in
example : locate toy substituted = .disputed 37 0 := by decide

set_option maxRecDepth 4096 in
example : locate toy correct = .pass := by decide

set_option maxRecDepth 4096 in
example : locate toy {correct with logits := 1} = .readout := by decide

set_option maxRecDepth 4096 in
example : locate toy {correct with answer := fun _ => 6} = .readout := by decide

example : locate toy {correct with layers := fun _ => 1} = .embedding := by decide
example : referee toy substituted 37 (some 0) = some false := by decide
example : referee toy substituted 38 (some 1) = some true := by decide
example : referee toy substituted 38 (some 0) = none := by decide
example : referee toy substituted 37 none = none := by decide

/-- A batching discrepancy at the challenged edge must not cause a charge. -/
example : locate { toy with batch := fun _ x => x + 1 } correct = .inconclusive := by
  decide

/-- Without local binding a different input can refute an honest digest.
Boundary zero collides, while boundary one distinguishes the values. -/
def collision : Plan 64 5 Nat Nat Nat :=
  { toy with boundary := fun j x => if j.val = 0 then 0 else x }

set_option maxRecDepth 4096 in
example : locate collision correct = .pass ∧
    referee collision correct 0 (some 1) = some false := by decide

/-- Without causality the claimed answer can serve as its own prediction. -/
def circular : Plan 0 1 Nat Nat Nat where
  embed := fun a => a 0
  step := fun _ x => x
  batch := fun _ x => x
  boundary := fun _ x => x
  head := fun x => (fun _ => x, x)

def echoPins (x : Nat) : Pins 0 1 Nat Nat := ⟨fun _ => x, fun _ => x, x⟩

example : locate circular (echoPins 0) = .pass ∧ locate circular (echoPins 1) = .pass := by
  decide

end Controls

#print axioms all_checks_iff_exact
#print axioms failed_exact_collision
#print axioms locate_disputed
#print axioms locate_correct
#print axioms dispute_exists
#print axioms accepted_answer

end Hfhss.BonsaiTrace
