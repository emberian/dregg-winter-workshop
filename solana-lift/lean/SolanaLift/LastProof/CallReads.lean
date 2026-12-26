-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Sim

/-!
# The input that must agree across calls of the verifier

The first call has three accounts and the following calls have two. The state account
also changes at each cut. Equating the entire input in `Rep.fixed` across calls would
therefore rule out the executions of interest. Here we compare the reads of the
individual steps instead. In particular the multiproof reads its own number of
siblings, without requiring any agreement past the end of the pool.
-/

namespace SolanaLift.LastProof
open SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist

set_option autoImplicit false

/-- The inputs to the two tree checks at a candidate pair of pool lengths. -/
structure TreeReads (p : Plan) (i cap at_ : Nat) (second : Option Second)
    (V W : Bytes) (u : Nat × Nat) : Prop where
  capBytes : chunks V cap (2 ^ (p.rounds[i]!).cap) = chunks W cap (2 ^ (p.rounds[i]!).cap)
  rows : rowsOf p i at_ V false second.isSome = rowsOf p i at_ W false second.isSome
  siblings : chunks V (get64 V (adr pool)).toNat u.1 = chunks W (get64 W (adr pool)).toNat u.1
  fixed : ∀ f, second = some f →
    chunks V f.cap (2 ^ p.fixed.cap) = chunks W f.cap (2 ^ p.fixed.cap) ∧
    rowsOf p i at_ V true true = rowsOf p i at_ W true true ∧
    chunks V ((get64 V (adr pool)).toNat + 32 * u.1) u.2 =
      chunks W ((get64 W (adr pool)).toNat + 32 * u.1) u.2

/-- Compare the roots, the row data and the siblings for any count consumed by
either input. No branch of a query is assumed to have accepted. -/
structure QueryReads (p : Plan) (i cap at_ : Nat) (second : Option Second)
    (I J V W : Bytes) : Prop where
  roots : ∀ j, j ≤ 27 → get64 I (adr (8 * j)) = get64 J (adr (8 * j))
  powers : ∀ j, j ≤ (p.rounds[i]!).D → get64 V (adr (8 * j)) = get64 W (adr (8 * j))
  digest : digestAt V = digestAt W
  nums : ∀ q, q < (p.rounds[i]!).t → numOf at_ V q = numOf at_ W q
  rows : ∀ q, q < (p.rounds[i]!).t → rowBytesOf p i at_ V q = rowBytesOf p i at_ W q
  symbols : ∀ q, q < (p.rounds[i]!).t → ∀ b, b < 2 ^ (p.rounds[i]!).k →
    symOf p i at_ V q b = symOf p i at_ W q b
  trees : ∀ u, MerkleAt p i cap at_ second V u ∨ MerkleAt p i cap at_ second W u →
    TreeReads p i cap at_ second V W u

namespace QueryReads
variable {p : Plan} {i cap at_ : Nat} {second : Option Second} {I J V W : Bytes}

theorem places (h : QueryReads p i cap at_ second I J V W) :
    placeOf p i V = placeOf p i W := by
  funext q
  unfold placeOf
  rw [h.digest]

theorem tree (h : QueryReads p i cap at_ second I J V W) :
    MerkleAt p i cap at_ second V = MerkleAt p i cap at_ second W := by
  funext u
  by_cases exists_ : MerkleAt p i cap at_ second V u ∨ MerkleAt p i cap at_ second W u
  · have r := h.trees u exists_
    have e := h.places
    obtain ⟨hc, hr, hs, hf⟩ := r
    simp only [MerkleAt, hc, hr, hs, e]
    cases second with
    | none => rfl
    | some f =>
      obtain ⟨hc', hr', hs'⟩ := hf f rfl
      simp only [hc', hr', hs']
  · exact propext ⟨fun x => False.elim (exists_ (.inl x)), fun x => False.elim (exists_ (.inr x))⟩

theorem used (h : QueryReads p i cap at_ second I J V W) :
    usedOf p i cap at_ second V = usedOf p i cap at_ second W := by
  classical
  exact congrArg (fun R : Nat × Nat → Prop => if he : ∃ u, R u then Classical.choose he else (0, 0)) h.tree

theorem points (h : QueryReads p i cap at_ second I J V W)
    (q : Nat) (hq : q < (p.rounds[i]!).t) :
    rootPowN V (p.rounds[i]!).D (placeOf p i V (numOf at_ V q)) =
    rootPowN W (p.rounds[i]!).D (placeOf p i W (numOf at_ W q)) := by
  rw [h.places, h.nums q hq]
  unfold rootPowN
  refine foldl_congr2 _ rfl fun _ j _ => ?_
  rw [h.powers _ (Nat.sub_le _ _)]

theorem need (h : QueryReads p i cap at_ second I J V W) (final : Nat) (w : Places) (σ : VSt) :
    QueriesNeed p i cap at_ final w second I σ = QueriesNeed p i cap at_ final w second J σ := by
  have e : (∀ j, j ≤ 27 → (get64 I (adr (8 * j))).toNat < prime) =
      (∀ j, j ≤ 27 → (get64 J (adr (8 * j))).toNat < prime) := by
    apply propext
    exact ⟨fun a j hj => by rw [← h.roots j hj]; exact a j hj, fun a j hj => by rw [h.roots j hj]; exact a j hj⟩
  simp only [QueriesNeed, e]

private theorem many {σ τ : VSt} {t n : Nat} {f g : Nat → Ext}
    (h : σ = τ) (he : ∀ j, j < n → f j = g j) : σ.putMany t n f = τ.putMany t n g := by
  subst τ
  unfold VSt.putMany
  congr 1
  funext x
  split
  · rw [he _ (by omega)]
  · rfl

private theorem words {σ τ : VSt} {t n : Nat} {f g : Nat → Nat}
    (h : σ = τ) (he : ∀ j, j < n → f j = g j) : σ.putWords t n f = τ.putWords t n g := by
  subst τ
  dsimp only [VSt.putWords]
  congr 1
  funext x
  split
  · rw [he _ (by omega)]
  · rfl

theorem values {σ : VSt} (h : QueryReads p i cap at_ second I J (viewMem I σ) (viewMem J σ))
    (final : Nat) (w : Places) :
    queriesVal p i cap at_ final w second I σ = queriesVal p i cap at_ final w second J σ := by
  have ev : ∀ q, q < (p.rounds[i]!).t →
      sumTo (fun b => CommRingOps.mul (symOf p i at_ (viewMem I σ) q b) (σ.val (w.table + 24 * b))) (2 ^ (p.rounds[i]!).k) =
      sumTo (fun b => CommRingOps.mul (symOf p i at_ (viewMem J σ) q b) (σ.val (w.table + 24 * b))) (2 ^ (p.rounds[i]!).k) := by
    intro q hq
    apply sumTo_congr
    intro b hb
    rw [h.symbols q hq b hb]
  have key : ∀ q, q < (p.rounds[i]!).t → keyOf p i at_ (viewMem I σ) q = keyOf p i at_ (viewMem J σ) q := by
    intro q hq
    unfold keyOf
    rw [h.places, h.nums q hq]
  unfold queriesVal
  dsimp only
  refine words (many ?_ ev) h.points
  simp only [h.used, h.tree, h.need]
  congr 6
  all_goals
    apply propext
    refine and_congr ?_ (and_congr ?_ (and_congr Iff.rfl (and_congr ?_ ?_)))
    · exact forall_congr' fun q => forall_congr' fun hq => by rw [h.nums q hq]
    · exact forall_congr' fun q => forall_congr' fun hq => by rw [key q (by omega), key (q + 1) hq]
    · exact forall_congr' fun _ => forall_congr' fun q => forall_congr' fun hq => by rw [h.rows q hq]
    · exact forall_congr' fun _ => forall_congr' fun q => forall_congr' fun hq => by rw [ev q hq, h.points q hq]

end QueryReads

/-- Read agreement at one primitive step. The five cases are the only primitive
steps that refer to the input argument of `Step.val1`. -/
def InputRead (E : Env) (I J : Bytes) (σ : VSt) : Step → Prop
  | .word _ a _ => get64 I (adr a) = get64 J (adr a)
  | .take a n => bytesAt I (adr a) n = bytesAt J (adr a) n
  | .canon a count => ∀ x, a ≤ x → x < a + 24 * count → (x - a) % 24 = 0 → elt I x = elt J x
  | .poolEnd => get64 I (adr accountData - 8) = get64 J (adr accountData - 8)
  | .queries _ i cap at_ _ _ second => QueryReads E.p i cap at_ second I J (viewMem I σ) (viewMem J σ)
  | _ => True

theorem InputRead.eq {E : Env} {I J : Bytes} {σ : VSt} {st : Step} (h : InputRead E I J σ st) :
    Step.val1 E I st σ = Step.val1 E J st σ := by
  cases st
  case word =>
    simp only [InputRead] at h
    simp only [Step.val1, h]
  case take =>
    simp only [InputRead] at h
    simp only [Step.val1, h]
  case poolEnd =>
    simp only [InputRead] at h
    simp only [Step.val1, h]
  case canon a count =>
    simp only [InputRead] at h
    simp only [Step.val1, VSt.known]
    congr 1
    funext x
    split
    · rename_i hx
      rw [h x hx.1 hx.2.1 hx.2.2]
    · rfl
  case queries =>
    simp only [InputRead] at h
    exact h.values _ _
  all_goals rfl

/-- Compare just the reads on the path of the simulated run, including those of
the separately assembled functions. -/
def SameReads (f : VSt → Step → VSt) (P : VSt → Step → Prop) : VSt → List Step → Prop
  | _, [] => True
  | σ, st :: l => P σ st ∧ SameReads f P (f σ st) l

theorem SameReads.eq {f g : VSt → Step → VSt} {P : VSt → Step → Prop}
    (e : ∀ σ st, P σ st → f σ st = g σ st) :
    ∀ {σ l}, SameReads f P σ l → List.foldl f σ l = List.foldl g σ l
  | _, [], _ => rfl
  | σ, st :: l, ⟨h, hs⟩ => by
    simp only [List.foldl_cons, ← e σ st h]
    exact SameReads.eq e hs

def BodyReads (E : Env) (I J : Bytes) (σ : VSt) : Step → Prop
  | .part _ body => SameReads (fun s st => Step.val1 E I st s) (InputRead E I J) σ body
  | st => InputRead E I J σ st

theorem BodyReads.eq {E : Env} {I J : Bytes} {σ : VSt} {st : Step} (h : BodyReads E I J σ st) :
    Step.val E I st σ = Step.val E J st σ := by
  cases st
  case part =>
    exact SameReads.eq (f := fun s st => Step.val1 E I st s) (g := fun s st => Step.val1 E J st s)
      (P := InputRead E I J) (fun _ _ e => e.eq) h
  all_goals
    simp only [BodyReads] at h
    exact InputRead.eq h

def SliceReads (E : Env) (I J : Bytes) (σ : VSt) (l : List Step) : Prop :=
  SameReads (fun s st => Step.val E I st s) (BodyReads E I J) σ l

theorem SliceReads.eq {E : Env} {I J : Bytes} {σ : VSt} {l : List Step}
    (h : SliceReads E I J σ l) : runV E I l σ = runV E J l σ :=
  SameReads.eq (f := fun s st => Step.val E I st s) (g := fun s st => Step.val E J st s)
    (P := BodyReads E I J) (fun _ _ e => e.eq) h

#assert_std_axioms SolanaLift.LastProof.QueryReads.values SolanaLift.LastProof.SliceReads.eq

end SolanaLift.LastProof
