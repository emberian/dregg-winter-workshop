import Dsig.Spine.OpeningFs
import Dsig.Spine.UniformZkByteCount
import Dsig.Piop.TwistMemPort
import Dsig.Piop.PointerLinkOneBinExt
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
set_option exponentiation.threshold 1024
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

/-- The finite pointwise test for a segment, independent of its alleged value. -/
def Read.matchesTable (d : Read) (m : Nat → GF2_64) : Bool :=
  (List.range (2 ^ d.point.length)).all fun i =>
    committedBitTable (R := E) m (lsbBits d.point.length i ++ d.sel) == d.tab i

theorem Read.matches_iff (d : Read) (m : Nat → GF2_64) :
    d.matchesTable m = true ↔ d.atTable m := by
  simp only [Read.matchesTable, List.all_eq_true, List.mem_range, beq_iff_eq, Read.atTable]

/-- It is enough to inspect the bounded list. Only the words read by
the claim matter, so agreement of representatives on the packed table
suffices even if their infinite tails differ. -/
theorem placed_of_list (r : Row) (hr : r.shapeOk = true) (hp : r.shape.proximity.isSome = true)
    (A : Strategy Output) (ds : List Read) (p inv : Perm)
    (listed : ∀ d ∈ ds, d.claim ∈ (A.run p inv).1.claims ∧
      d.point.length + d.sel.length = 6 + r.shape.wordVars ∧
      (closeWords r hr hp (extract0 r.target.digestBytes r (A.run p inv).2 (A.run p inv).1.root)).all
        d.matchesTable = true) :
    Placed r A ds p inv := by
  intro d hd
  obtain ⟨mem, len, check⟩ := listed d hd
  refine ⟨mem, fun m hm => ?_⟩
  obtain ⟨w, hw, same⟩ := (OpeningFs.closeWords_decodes r hr hp _).2.2 m hm
  have matchW := (d.matches_iff w).mp (List.all_eq_true.mp check w hw)
  intro i hi
  let bs := lsbBits d.point.length i ++ d.sel
  have ilt : bitsNat (bs.drop 6) < 2 ^ BinPcsVerify.wordVars r := by
    have l : (bs.drop 6).length = BinPcsVerify.wordVars r := by
      unfold bs
      rw [List.length_drop, List.length_append, lsbBits_length, len, Nat.add_sub_cancel_left]
      rfl
    have lt := bitsNat_lt (bs.drop 6)
    rw [l] at lt
    exact lt
  have h := matchW i hi
  unfold committedBitTable at h
  rw [same _ ilt] at h
  exact h

open Dsig.Spine.BinPcsVerify (baseFoldOf Proof)
open Dsig.Spine.OpeningHonest (deployedMember honestMembers_deployed)
open Dsig.Spine.UniformZkVerifySound (binPcsPowAccepts)
open Dsig.Spine.UniformZkCoins (grindCount)

/-- For the same segment read, the interactive verifier's error on the
full grinding and challenge space. This uses the actual members of the
decoded list. The separate permutation theorem below needs round bounds. -/
theorem wrong_read_interactive [Dsig.Emit.Duplex.Permutation] (r : Row)
    (hr : r.shapeOk = true) (hp : r.shape.proximity.isSome = true)
    (meets : r.meets = true) (x : Nat → GF2_64) (root : List UInt8)
    (claims : List (Claim E)) (pf : Proof) (d : Read)
    (size : claims.length ≤ Row.maxClaims)
    (lens : ∀ cl ∈ claims, cl.1.length = 6 + r.shape.wordVars)
    (mem : d.claim ∈ claims) (wrong : d.value ≠ Twist.mle d.tab d.point)
    (layout : (closeWords r hr hp x).all d.matchesTable = true)
    (bf : ∀ η α, CWYZ26_AffineBaseFoldSound bin320 r.shape
      (baseFoldOf (.turboShake r.target.digestBytes) r root pf η α)
      ((closeWords r hr hp x).map (deployedFold r)) False) :
    let S := BinExt320.elems
    let coins := coinPairs (List.range (grindCount r * 2 ^ r.powBits))
      (coinPairs (coinPairs S S) (coinPairs (Twist.tuples (coinPairs S S) r.shape.wordVars)
        (Dsig.ConcreteSecurity.words r.shape.numFibers r.queries)))
    Frac.ofDiv (coins.filter (binPcsPowAccepts r root claims pf)).length coins.length ≤
      Frac.twoNeg r.openingBits := by
  let ws := closeWords r hr hp x
  let members := ws.map fun w => deployedMember r w claims
  have honest := honestMembers_deployed r (Nat.le_of_lt (OpeningFs.shape_facts r hr).2.2.1)
  have finals : members.map BinPcsMember.trueFinal = ws.map (deployedFold r) := by
    unfold members
    rw [List.map_map]
    exact List.map_congr_left fun w _ => (honest w claims lens).2.2
  refine BinPcsVerify.verify_opening_sound (.turboShake r.target.digestBytes) r
    (Row.openingSound_of_meets meets) r.target.fieldBits_le_320 root pf (grindCount r)
    (Nat.two_pow_pos _) claims size lens False members ?_ ?_ ?_ (fun h => h)
  · intro m hm
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
    exact (honest w claims lens).1
  · rw [finals]; exact bf
  · intro m hm
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
    refine ⟨d.claim, mem, fun h => wrong (d.correct w ((d.matches_iff w).mp
      (List.all_eq_true.mp layout w hw)) ?_)⟩
    rwa [(honest w claims lens).2.1] at h

theorem reads_of_not_false {r : Row} {A : Strategy Output} {ds : List Read} {p inv : Perm}
    (place : Placed r A ds p inv) (ok : Accepts p r (A.run p inv).1)
    (no : ¬ FsEvent r A p inv) :
    ∀ d ∈ ds, d.value = Twist.mle d.tab d.point := by
  intro d hd
  obtain ⟨mem, layout⟩ := place d hd
  apply Classical.byContradiction
  intro ne
  exact no ⟨ok, fun m hm => ⟨d.claim, mem, fun h => ne (d.correct m (layout m hm) h)⟩⟩

private theorem union_le (X : Type) (xs : List X) (len : 0 < xs.length)
    (p q r : X → Bool) (sub : ∀ x ∈ xs, p x = true → q x = true ∨ r x = true) :
    Frac.ofDiv (xs.filter p).length xs.length ≤
    Frac.ofDiv (xs.filter q).length xs.length + Frac.ofDiv (xs.filter r).length xs.length := by
  have h := Nat.le_trans (Twist.length_filter_mono xs p (fun x => q x || r x)
    (fun x hx hp => (Bool.or_eq_true _ _).mpr (sub x hx hp))) (length_filter_or_le xs q r)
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

/-- A replay gets only the forward permutation and the output of this
very strategy. Its challenge distribution has to be accounted for. -/
abbrev Replay := Perm → Output → List E
abbrev Challenge := Perm → Perm → List E

def challenges (A : Strategy Output) (replay : Replay) : Challenge :=
  fun p inv => replay p (A.run p inv).1

open Classical in
noncomputable def hits (f : Challenge) (t : List E) (σ : List KeccakState) :=
  decide (f (ofOrdering σ) (ofOrderingInv σ) = t)

/-- The measured multiplicity overhead. This is one for uniform projections,
and can reach the size of the challenge space for a constant replay. -/
noncomputable def overhead (f : Challenge) (S : List (List E)) : Nat :=
  UniformZkByteCount.concentration (orderings allStates) S (hits f)

open Classical in
theorem projected (f : Challenge) (S : List (List E)) (hpos : 0 < S.length)
    (e : List E → Bool) (ε : Frac)
    (h : Frac.ofDiv (S.filter e).length S.length ≤ ε) :
    permFrac (fun p inv => f p inv ∈ S ∧ e (f p inv) = true) ≤ (overhead f S : Frac) * ε := by
  unfold permFrac
  rw [List.countP_eq_length_filter]
  have cap := (UniformZkByteCount.concentration_le _ (orderings_pos allStates) S (hits f)
    (overhead f S)).mp (Nat.le_refl _)
  refine share_transfer _ S (orderings_pos _) hpos _ e (hits f) (overhead f S) ε ?_ cap h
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
    (check : List E → Prop) (ds : List E → List Read)
    (e : List E → Bool) (ε : Frac)
    (complete : ∀ t ∈ S, check t → (∀ d ∈ ds t, d.value = Twist.mle d.tab d.point) → e t = true)
    (bound : Frac.ofDiv (S.filter e).length S.length ≤ ε) :
    permFrac (session r A f S check ds) ≤ fsBound r Q (errOf r N) (prefixBudget A) + (overhead f S : Frac) * ε := by
  refine Frac.le_trans (perm_union _ (FsEvent r A) _ ?_) (Frac.add_le_add
    (OpeningFs.opening_fs_sound_of_proximity r hr hp Q N hfs hrounds A hA)
    (projected f S hpos e ε bound))
  rintro p inv ⟨hs, hc, place, ok⟩
  by_cases h : FsEvent r A p inv
  · exact .inl h
  · exact .inr ⟨hs, complete _ hs hc (reads_of_not_false place ok h)⟩

/-- The paired receiver and opening check, with the challenge tuple
replayed from the same output as the opening. -/
def accepted (r : Row) (A : Strategy Output) (replay : Replay) (S : List (List E))
    (check : List E → Prop) : Event :=
  fun p inv => challenges A replay p inv ∈ S ∧ check (challenges A replay p inv) ∧
    Accepts p r (A.run p inv).1

def misplaced (r : Row) (A : Strategy Output) (replay : Replay)
    (ds : List E → List Read) : Event :=
  fun p inv => Accepts p r (A.run p inv).1 ∧ ¬ Placed r A (ds (challenges A replay p inv)) p inv

/-- Charge the layout failure separately so every run of the receiver is counted. -/
theorem accepted_le (r : Row) (hr : r.shapeOk = true) (hp : r.shape.proximity.isSome = true)
    (Q : Nat) (N : Nat → Nat) (hfs : RbrFiatShamir r Q)
    (hrounds : ∀ x, ∃ bad goodFib,
      FoldRoundSound r.shape N ((closeWords r hr hp x).map (deployedFold r))
        (iopFoldAcc r x) bad goodFib ∧
      QueryRoundSound r.shape ((closeWords r hr hp x).map (deployedFold r)) bad goodFib)
    (A : Strategy Output) (hA : A.Within Q)
    (replay : Replay) (S : List (List E)) (hpos : 0 < S.length)
    (check : List E → Prop) (ds : List E → List Read)
    (e : List E → Bool) (ε : Frac)
    (complete : ∀ t ∈ S, check t → (∀ d ∈ ds t, d.value = Twist.mle d.tab d.point) → e t = true)
    (bound : Frac.ofDiv (S.filter e).length S.length ≤ ε) :
    permFrac (accepted r A replay S check) ≤ permFrac (misplaced r A replay ds) +
      (fsBound r Q (errOf r N) (prefixBudget A) + (overhead (challenges A replay) S : Frac) * ε) := by
  refine Frac.le_trans (perm_union _ (misplaced r A replay ds) _ ?_) (Frac.add_le_add
    (Frac.le_refl _) (session_le r hr hp Q N hfs hrounds A hA (challenges A replay) S hpos
      check ds e ε complete bound))
  rintro p inv ⟨hs, hc, ok⟩
  by_cases placed : Placed r A (ds (challenges A replay p inv)) p inv
  · exact .inr ⟨hs, hc, placed, ok⟩
  · exact .inl ⟨ok, placed⟩

open Classical in
theorem perm_mono {a b : Event} (sub : ∀ p inv, a p inv → b p inv) :
    permFrac a ≤ permFrac b := by
  have len := orderings_pos allStates
  unfold permFrac
  simp only [List.countP_eq_length_filter, Frac.ofDiv, dite_eq_left len, Frac.le_def]
  apply Nat.mul_le_mul_right
  apply Twist.length_filter_mono
  intro σ _
  simp only [decide_eq_true_eq]
  exact sub _ _

section Pointer
open Dsig.Piop.PointerLink.One

def pointerReads (L : Shape) (T : Tables) (P : Prover E) (a b c : List Bool)
    (t : List E) : List Read :=
  [⟨bits T.tW, a, V.ptT L t, V.tbv L P t⟩,
   ⟨bits T.hW, b, V.ptH L t, V.hbv L P t⟩,
   ⟨bits T.pW, c, V.ptP L t, V.pbv L P t⟩]

/-- On a false pointer link the three accepted subcube claims, off the
layout and opening errors, are exactly the event counted by the interactive
pointer theorem. -/
theorem pointer_share_le (r : Row) (hr : r.shapeOk = true) (hp : r.shape.proximity.isSome = true)
    (Q : Nat) (N : Nat → Nat) (hfs : RbrFiatShamir r Q)
    (hrounds : ∀ x, ∃ bad goodFib,
      FoldRoundSound r.shape N ((closeWords r hr hp x).map (deployedFold r))
        (iopFoldAcc r x) bad goodFib ∧
      QueryRoundSound r.shape ((closeWords r hr hp x).map (deployedFold r)) bad goodFib)
    (A : Strategy Output) (hA : A.Within Q) (replay : Replay)
    (L : Shape) (hL : L.Valid) (T : Tables) (hT : ∀ q, T.tW q < 2 ^ 64 ∧ T.hW q < 2 ^ 64)
    (P : Prover E) (a b c : List Bool) (bad : ¬ Good L T) :
    let S := Twist.tuples BinExt320.elems L.N
    permFrac (accepted r A replay S (V.Accepts L P Twist.binNode)) ≤
      permFrac (misplaced r A replay (pointerReads L T P a b c)) +
        (fsBound r Q (errOf r N) (prefixBudget A) + (overhead (challenges A replay) S : Frac) *
        Frac.ofDiv (errorNumerator L) (2 ^ 320)) := by
  intro S
  have pos : 0 < S.length := by
    rw [length_tuples_eq, BinExt320.length_elems]
    exact Nat.pow_pos (Nat.two_pow_pos _)
  refine accepted_le r hr hp Q N hfs hrounds A hA replay S pos _ (pointerReads L T P a b c)
    (fun t => decide (V.Accepts L P Twist.binNode t ∧ V.ClaimsHold L T P t)) _ ?_ ?_
  · intro t _ hc hd
    simp only [pointerReads, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at hd
    exact decide_eq_true ⟨hc, hd⟩
  · apply OpeningFs.ofDiv_le_mk _ _ _ _ (Nat.two_pow_pos _) pos
    rw [length_tuples_eq, BinExt320.length_elems]
    exact pointer_link_sound_binExt L hL T hT P bad
end Pointer

section Lanes

open Dsig.Piop.Twist Dsig.Piop.Twist.Wide
open Dsig.Piop.PointerLink.One (bitsPt length_bitsPt bitsPt_eq bitIndex_range)
open CommRingOps (mul)

/-- One lifted bit-column read for each lane, with lane address below
the cycle variables, as in wordOf. -/
def laneReads (lw pt : List E) (sel : List Bool) (L vals : Nat → E) : List Read :=
  (List.range (2 ^ lw.length)).map fun i =>
    ⟨L, sel, bitsPt i lw.length ++ pt, vals i⟩

def combine (lw : List E) (vals : Nat → E) : E :=
  sumTo (fun i => mul (laneVal lw i) (vals i)) (2 ^ lw.length)

theorem combine_eq (lw pt : List E) (sel : List Bool) (L vals : Nat → E)
    (openings : ∀ d ∈ laneReads lw pt sel L vals, d.value = mle d.tab d.point) :
    combine lw vals = mle (wordOf lw L) pt := by
  rw [← sum_laneFold, combine]
  apply sumTo_congr
  intro i hi
  have h : vals i = mle L (bitsPt i lw.length ++ pt) :=
    openings _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  rw [← mle_laneFold lw L pt _ (length_bitsPt i _), bitsPt_eq, mle_bits,
    bitIndex_range, Nat.mod_eq_of_lt hi] at h
  rw [h]

/-- A false word in an accepted opening of the three bit planes is a
false opening, for every replay of the enclosing challenges. -/
theorem words_false_le (r : Row) (A : Strategy Output) (replay : Replay)
    (I : WInst E) (P : WProver E) (a b c : List Bool) :
    permFrac (fun p inv =>
      let t := challenges A replay p inv
      Accepts p r (A.run p inv).1 ∧ ¬ V.WordsOk I P t ∧
      ∃ x y z, V.we I P t 0 = combine I.lw x ∧ V.we I P t 1 = combine I.lw y ∧
        V.we I P t 2 = combine I.lw z ∧
        Placed r A (laneReads I.lw (V.rp I t) a I.Lrv x ++
          laneReads I.lw (V.rp I t) b I.Lwv y ++ laneReads I.lw (V.rp I t) c I.Linc z) p inv) ≤
    permFrac (FsEvent r A) := by
  apply perm_mono
  rintro p inv ⟨ok, bad, x, y, z, hx, hy, hz, laid⟩
  apply Classical.byContradiction
  intro notFalse
  have h := reads_of_not_false laid ok notFalse
  rw [List.forall_mem_append, List.forall_mem_append] at h
  apply bad
  exact ⟨hx.trans (combine_eq _ _ a _ _ h.1.1), hy.trans (combine_eq _ _ b _ _ h.1.2),
    hz.trans (combine_eq _ _ c _ _ h.2)⟩

end Lanes


#assert_std_axioms wrong_read_interactive Read.correct placed_of_list reads_of_not_false perm_union projected session_le
  accepted_le pointer_share_le combine_eq words_false_le
end Dsig.Spine.OpeningReceiver
