import Dsig.Spine.OpeningFs
import Dsig.Spine.UniformZkByteCount
import Dsig.Piop.TwistMemPort
import Dsig.Piop.PointerLinkOneEnd
import Dsig.Piop.TwistWideVerifier

/-!
# Counting a receiver with an authenticated list of segment reads

Each segment selector fixes the high coordinates of one opening claim.
The comparison is against *all* close words for the extracted commitment.
It applies to a coprocessor that returns those claims directly. A reduction
that batches them first must also account for its own error.
-/

namespace Dsig.Spine.OpeningReceiver

set_option autoImplicit false
set_option maxHeartbeats 450000

open Dsig.Emit Dsig.BinField Dsig.Piop
open Dsig.Spine.FiatShamir
open Dsig.Spine.OpeningFs (RbrFiatShamir FsEvent fsBound errOf closeWords iopFoldAcc)
open Dsig.Spine.OpeningRounds (FoldRoundSound QueryRoundSound)
open Dsig.Spine.OpeningHonest (deployedFold)
open Dsig.Spine.OpeningExtract (Close extract0 ExtractedFalse)
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open UniformZkByteCount (share_transfer)

abbrev E := BinExt320
abbrev Perm := KeccakState → KeccakState
abbrev Event := Perm → Perm → Prop

/-- Place the low coordinates of an extension in the subcube named by sel. -/
structure Read where
  tab : Nat → E
  sel : List Bool
  point : List E
  value : E

def Read.claim (d : Read) : Claim E := (d.point ++ d.sel.map Dsig.Category.bit, d.value)

def Read.atTable (d : Read) (m : Nat → GF2_64) : Prop :=
  ∀ i < 2 ^ d.point.length, committedBitTable (R := E) m
    (lsbBits d.point.length i ++ d.sel) = d.tab i

theorem Read.correct (d : Read) (m : Nat → GF2_64) (layout : d.atTable m)
    (opened : d.claim.Holds (committedBitTable m)) : d.value = Twist.mle d.tab d.point := by
  change Dsig.Category.mle (d.point ++ d.sel.map Dsig.Category.bit) (committedBitTable m) = d.value at opened
  rw [mle_lift, ClaimBatch.mle_eq_twist] at opened
  exact opened.symm.trans (Twist.mle_congr _ layout)

/-- Conditions on the commitment and the claimed points alone. They
make no assertion about the truth of any claimed value. -/
def Placed (r : Row) (A : Strategy Output) (ds : List Read) (p inv : Perm) : Prop :=
  let run := A.run p inv
  let x := extract0 r.target.digestBytes r run.2 run.1.root
  ∀ d ∈ ds, d.claim ∈ run.1.claims ∧ ∀ m, Close r x m → d.atTable m

theorem reads_of_not_false {r : Row} {A : Strategy Output} {ds : List Read} {p inv : Perm}
    (place : Placed r A ds p inv) (ok : Accepts p r (A.run p inv).1)
    (no : ¬ FsEvent r A p inv) :
    ∀ d ∈ ds, d.value = Twist.mle d.tab d.point := by
  intro d hd
  obtain ⟨mem, layout⟩ := place d hd
  apply Classical.byContradiction
  intro ne
  exact no ⟨ok, fun m hm => ⟨d.claim, mem, fun h => ne (d.correct m (layout m hm) h)⟩⟩⟩

private theorem union_le (X : Type) (xs : List X) (len : 0 < xs.length)
    (p q r : X → Bool) (sub : ∀ x ∈ xs, p x = true → q x = true ∨ r x = true) :
    Frac.ofDiv (xs.filter p).length xs.length ≤
    Frac.ofDiv (xs.filter q).length xs.length + Frac.ofDiv (xs.filter r).length xs.length := by
  have h := Nat.le_trans (Twist.length_filter_mono xs p (fun x => q x || r x)
    (fun x hx hp => Bool.or_eq_true.mpr (sub x hx hp))) (length_filter_or_le xs q r)
  simp only [Frac.ofDiv, dite_eq_left len, Frac.le_def]
  change (xs.filter p).length * (xs.length * xs.length) ≤
    ((xs.filter q).length * xs.length + (xs.filter r).length * xs.length) * xs.length
  rw [← Nat.add_mul, Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

open Classical in
theorem perm_union (a b c : Event) (sub : ∀ p inv, a p inv → b p inv ∨ c p inv) :
    permFrac a ≤ permFrac b + permFrac c := by
  unfold permFrac
  simp only [List.countP_eq_length_filter]
  apply union_le _ _ (orderings_pos allStates)
  intro σ _
  simp only [decide_eq_true_eq]
  exact sub _ _

abbrev Challenge := Perm → Perm → List E

open Classical in
noncomputable def hits (f : Challenge) (t : List E) (σ : List KeccakState) :=
  decide (f (ofOrdering σ) (ofOrderingInv σ) = t)

/-- The exact simulator overhead. K = 1 for balanced projections. -/
def Balanced (f : Challenge) (S : List (List E)) (K : Nat) : Prop :=
  ∀ t ∈ S, ((orderings allStates).filter (hits f t)).length * S.length ≤
    K * (orderings allStates).length

/-- Without distribution information a full-space loss is always safe.
Sharper K needs a separate calculation about the challenge source. -/
theorem balanced_trivial (f : Challenge) (S : List (List E)) : Balanced f S S.length := by
  intro t _
  rw [Nat.mul_comm S.length]
  exact Nat.mul_le_mul_right _ (List.length_filter_le _ _)

open Classical in
theorem projected (f : Challenge) (S : List (List E)) (hpos : 0 < S.length)
    (K : Nat) (cap : Balanced f S K) (e : List E → Bool) (ε : Frac)
    (h : Frac.ofDiv (S.filter e).length S.length ≤ ε) :
    permFrac (fun p inv => f p inv ∈ S ∧ e (f p inv) = true) ≤ (K : Frac) * ε := by
  unfold permFrac
  rw [List.countP_eq_length_filter]
  refine share_transfer _ S (orderings_pos _) hpos _ e (hits f) K ε ?_ cap h
  intro σ _ he
  simp only [decide_eq_true_eq] at he
  exact ⟨_, he.1, he.2, by simp only [hits, decide_eq_true_eq]⟩

def session (r : Row) (A : Strategy Output) (f : Challenge) (S : List (List E))
    (check : List E → Prop) (ds : List E → List Read) : Event :=
  fun p inv => f p inv ∈ S ∧ check (f p inv) ∧ Placed r A (ds (f p inv)) p inv ∧
    Accepts p r (A.run p inv).1

/-- Count an accepted session with correctly placed segments. The first
term pays for *no* close word satisfying the claims, the second for the
interactive verifier accepting with true claims on a false statement. -/
theorem session_le (r : Row) (hr : r.shapeOk = true) (hp : r.shape.proximity.isSome = true)
    (Q : Nat) (N : Nat → Nat) (hfs : RbrFiatShamir r Q)
    (hrounds : ∀ x, ∃ bad goodFib,
      FoldRoundSound r.shape N ((closeWords r hr hp x).map (deployedFold r))
        (iopFoldAcc r x) bad goodFib ∧
      QueryRoundSound r.shape ((closeWords r hr hp x).map (deployedFold r)) bad goodFib)
    (A : Strategy Output) (hA : A.Within Q)
    (f : Challenge) (S : List (List E)) (hpos : 0 < S.length)
    (K : Nat) (cap : Balanced f S K) (check : List E → Prop) (ds : List E → List Read)
    (e : List E → Bool) (ε : Frac)
    (complete : ∀ t ∈ S, check t → (∀ d ∈ ds t, d.value = Twist.mle d.tab d.point) → e t = true)
    (bound : Frac.ofDiv (S.filter e).length S.length ≤ ε) :
    permFrac (session r A f S check ds) ≤ fsBound r Q (errOf r N) (prefixBudget A) + (K : Frac) * ε := by
  refine Frac.le_trans (perm_union _ (FsEvent r A) _ ?_) (Frac.add_le_add
    (OpeningFs.opening_fs_sound_of_proximity r hr hp Q N hfs hrounds A hA)
    (projected f S hpos K cap e ε bound))
  rintro p inv ⟨hs, hc, place, ok⟩
  by_cases h : FsEvent r A p inv
  · exact .inl h
  · exact .inr ⟨hs, complete _ hs hc (reads_of_not_false place ok h)⟩

section Pointer
open Dsig.Piop.PointerLink.One

def pointerReads (L : Shape) (T : Tables) (P : Prover E) (a b c : List Bool)
    (t : List E) : List Read :=
  [⟨bits T.tW, a, V.ptT L t, V.tbv L P t⟩,
   ⟨bits T.hW, b, V.ptH L t, V.hbv L P t⟩,
   ⟨bits T.pW, c, V.ptP L t, V.pbv L P t⟩]

/-- The segment reads give the exact interactive predicate under the count. -/
theorem pointer_event (L : Shape) (T : Tables) (P : Prover E) (a b c : List Bool)
    (node : Nat → E) (t : List E) :
    (V.Accepts L P node t ∧ ∀ d ∈ pointerReads L T P a b c t, d.value = Twist.mle d.tab d.point) ↔
      (V.Accepts L P node t ∧ V.ClaimsHold L T P t) := by
  simp only [pointerReads, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, V.ClaimsHold]
end Pointer

#assert_std_axioms Read.correct reads_of_not_false perm_union projected session_le pointer_event
end Dsig.Spine.OpeningReceiver
