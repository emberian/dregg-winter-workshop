-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.Boundaries

/-!
# Chains that forked long ago, compared where they forked

From two summaries alone a reader cannot tell where two chains parted, so `ForkChoice` compares the least window density
of each whole history, and one weak stretch lowers a chain's for ever (`tooth_a_weak_window_before_the_fork`). With the
boundary records (`Boundaries`) the fork is shown, and the comparison is the one of Ouroboros Genesis: the blocks of
each chain in one window after the fork.

* `ForkCert`: the records each chain has from some record both have. `check` hashes them up to the two summaries'
  digests and asks that the first after the shared ones differ.
* `forkAt`: the first sub-window at whose end the two chains hold different blocks. `fork_point`: of chains that the
  two tips follow, the records agree at every boundary before it and differ at it, whoever made the certificate, unless
  the blocks hashed are `Broken`.
* The window: the sub-window of the fork and `settleSubWindows` more are passed over, since honest producers may
  still be on both sides there; then `forkSubWindows` sub-windows are counted on both chains.
  `better_long_iff`: the rule prefers the chain with more blocks in those slots. Nothing before the fork enters
  (`verdict_ignores_history`, `tooth_a_weak_window_before_the_fork_is_passed`).
* `honest_chain_beats_fork_shown`: a chain with more blocks in the window than producers off the rules won slots there
  beats a fork whose blocks in the window are theirs. It asks nothing of the chain elsewhere, and nothing of the fork's
  blocks in the stretch passed over. `fork_window_one_seed`: with the window inside the slots that follow the cutoff,
  every block in it is drawn with a seed fixed before the fork.
* From summaries alone (`ForkChoice`): a chain's least density is at most its count in the window
  (`density_le_fork_window`), so a reader whose own chain shows a density above what the other has in the window needs
  only the other side's records, and under the old margin both rules agree (`dense_chain_beats_fork_shown`).

Not decided by counting: a fork whose own window is one in which the honest chain was weak
(`tooth_an_outage_after_the_fork`). Ouroboros Genesis does not decide it either. A checkpoint does: the digest of a
header settled elsewhere. `checkpoint_or_count`: a tip that goes on from the checkpoint's records forks after every
boundary they record, and is then compared in a window that lies after them; any other tip the checkpoint refuses. So
the honest chain needs its margin only in windows after its last checkpoint, and an outage costs it nothing once a
header after the outage is settled.
-/

namespace PanZk.Zkvm.Samasika

open PanZk.Zkvm.SolanaSquared.Book (Dg Comp Asked Broken chainFrom chain ChainIn chain_eq)

set_option autoImplicit false

/-- The tip's own record: what a boundary after it would record. -/
def Tip.mark (t : Tip) : Record := ⟨t.hash, t.summary.chainLength, t.summary.globalSlot⟩

/-- The records two chains have from a record of both on: the digest of the records before, the shared ones, and each
chain's own after them. -/
structure ForkCert where
  before : Dg
  shared : List Record
  left : List Record
  right : List Record
  deriving DecidableEq, Repr

namespace ForkCert

def marksLeft (c : ForkCert) (a : Tip) : List Record := c.shared ++ (c.left ++ [a.mark])
def marksRight (c : ForkCert) (b : Tip) : List Record := c.shared ++ (c.right ++ [b.mark])

/-- The first record of each chain that the other is not shown to have. -/
def firstLeft (c : ForkCert) (a : Tip) : Record := (c.left ++ [a.mark]).headD a.mark
def firstRight (c : ForkCert) (b : Tip) : Record := (c.right ++ [b.mark]).headD b.mark

/-- The records hash up to both digests, something is shared unless the records are whole, and the chains part. -/
def check (H : Comp) (c : ForkCert) (a b : Tip) : Bool :=
  (c.shared ++ c.left).all Record.fits && (c.shared ++ c.right).all Record.fits && a.mark.fits && b.mark.fits &&
    decide (chainFrom H c.before ((c.shared ++ c.left).map (Record.leaf H)) = a.summary.boundaries) &&
    decide (chainFrom H c.before ((c.shared ++ c.right).map (Record.leaf H)) = b.summary.boundaries) &&
    (!c.shared.isEmpty || decide (c.before = Dg.zero)) && decide (c.firstLeft a ≠ c.firstRight b)

/-- The first sub-window at whose end the two chains hold different blocks. -/
def forkAt (p : Params) (c : ForkCert) (a b : Tip) : Nat :=
  min (p.subWindow (c.firstLeft a).slot) (p.subWindow (c.firstRight b).slot)

/-- The boundary before the window compared, and the one that ends it. -/
def lo (p : Params) (c : ForkCert) (a b : Tip) : Nat := c.forkAt p a b + p.settleSubWindows
def hi (p : Params) (c : ForkCert) (a b : Tip) : Nat := c.lo p a b + p.forkSubWindows

/-- The window compared, as slots `[windowStart, windowEnd)`. -/
def windowStart (p : Params) (c : ForkCert) (a b : Tip) : Nat := (c.lo p a b + 1) * p.subWindowSlots
def windowEnd (p : Params) (c : ForkCert) (a b : Tip) : Nat := (c.hi p a b + 1) * p.subWindowSlots

def countLeft (p : Params) (c : ForkCert) (a b : Tip) : Nat :=
  countAt p (c.marksLeft a) (c.hi p a b) - countAt p (c.marksLeft a) (c.lo p a b)
def countRight (p : Params) (c : ForkCert) (a b : Tip) : Nat :=
  countAt p (c.marksRight b) (c.hi p a b) - countAt p (c.marksRight b) (c.lo p a b)

/-- The left chain has more blocks in the window; a tie goes as in `ForkChoice`. -/
def prefers (p : Params) (c : ForkCert) (a b : Tip) : Bool :=
  decide (c.countRight p a b < c.countLeft p a b) ||
    (decide (c.countRight p a b = c.countLeft p a b) && decide (tieRank b < tieRank a))

/-- The same records, for the two tips the other way round. -/
def swap (c : ForkCert) : ForkCert := { c with left := c.right, right := c.left }

/-- The blocks the checker hashes were asked. -/
structure Hashed (H : Comp) (Q : Asked) (c : ForkCert) : Prop where
  left : ChainIn H Q c.before ((c.shared ++ c.left).map (Record.leaf H))
  right : ChainIn H Q c.before ((c.shared ++ c.right).map (Record.leaf H))
  hashed : ∀ r ∈ c.shared ++ c.left ++ c.right, Q r.name r.block

end ForkCert

/-- `a` is strictly better than `b`: by length when they parted lately, and otherwise by the blocks in the window after
the fork the certificate shows. Without a certificate that checks, neither is better. -/
def betterWith (p : Params) (H : Comp) (now : Nat) (a b : Tip) (c : ForkCert) : Bool :=
  if shortRange p now a b then decide (tieRank b < tieRank a) else c.check H a b && c.prefers p a b

/-- Keep the current tip unless the candidate is better; `c` has the current tip's records on the left. -/
def selectWith (p : Params) (H : Comp) (now : Nat) (current candidate : Tip) (c : ForkCert) : Tip :=
  if betterWith p H now candidate current c.swap then candidate else current

/-! ## Chains -/

/-- The tip `t` is of the chain of the blocks `bs` on the genesis block, and the blocks its records were hashed in
were asked. -/
structure Follows (p : Params) (H : Comp) (Q : Asked) (seed stakes hash : Dg) (bs : List Block) (t : Tip) : Prop where
  replays : t.summary = replay p H (genesis p seed stakes hash) bs
  ascending : Ascending 0 bs
  fits : t.mark.fits = true
  chained : ChainIn H Q Dg.zero ((recordsFrom p 1 0 bs).map (Record.leaf H))
  hashed : ∀ r ∈ recordsFrom p 1 0 bs, Q r.name r.block

section
variable {p : Params} {H : Comp} {Q : Asked} {seed stakes hash : Dg}

theorem Follows.marks {bs : List Block} {t : Tip} (f : Follows p H Q seed stakes hash bs t) :
    marksFrom p t.hash 1 0 bs = recordsFrom p 1 0 bs ++ [t.mark] := by
  have := marksFrom_eq p H t.hash bs (genesis p seed stakes hash)
  rw [← f.replays] at this
  exact this

theorem Follows.digest {bs : List Block} {t : Tip} (f : Follows p H Q seed stakes hash bs t) :
    t.summary.boundaries = chain H ((recordsFrom p 1 0 bs).map (Record.leaf H)) := by
  rw [f.replays]; exact replay_boundaries p H bs (genesis p seed stakes hash)

theorem Follows.recorded {bs : List Block} {t : Tip} (f : Follows p H Q seed stakes hash bs t) :
    Recorded H Q Dg.zero (recordsFrom p 1 0 bs) := by
  refine ⟨f.chained, f.hashed, fun r hr => ?_⟩
  have := records_lt p H bs (genesis p seed stakes hash) f.ascending r hr
  rw [← f.replays] at this
  obtain ⟨f1, f2⟩ := Bool.and_eq_true_iff.mp f.fits
  have f1 : t.summary.chainLength < 2 ^ 64 := of_decide_eq_true f1
  have f2 : t.summary.globalSlot < 2 ^ 64 := of_decide_eq_true f2
  simp only [Record.fits, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem Follows.sorted {bs : List Block} {t : Tip} (f : Follows p H Q seed stakes hash bs t) :
    (recordsFrom p 1 0 bs ++ [t.mark]).Pairwise fun r r' => p.subWindow r.slot < p.subWindow r'.slot :=
  f.marks ▸ marks_sorted p t.hash bs 1 0 f.ascending

end

/-! ## Lists of records in order -/

theorem getLast?_append_cons {α : Type} (l : List α) (b : α) (m : List α) :
    (l ++ b :: m).getLast? = (b :: m).getLast? := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : l ++ b :: m with
    | nil => simp at h
    | cons z zs => rw [List.cons_append, h, List.getLast?_cons_cons, ← h, ih]

/-- Sub-windows rise along the list. -/
abbrev InOrder (p : Params) (l : List Record) : Prop := l.Pairwise fun r r' => p.subWindow r.slot < p.subWindow r'.slot

section
variable {p : Params}

theorem filter_later_nil {x : Record} {l : List Record} {j : Nat} (s : InOrder p (x :: l)) (h : j < p.subWindow x.slot) :
    (x :: l).filter (fun r => decide (p.subWindow r.slot ≤ j)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro r hr
  simp only [decide_eq_true_eq]
  rcases List.mem_cons.mp hr with rfl | hr
  · omega
  · have := (List.pairwise_cons.mp s).1 r hr; omega

theorem recAt_before {P l : List Record} {x : Record} {j : Nat} (s : InOrder p (P ++ x :: l))
    (h : j < p.subWindow x.slot) : recAt p (P ++ x :: l) j = recAt p P j := by
  unfold recAt
  rw [List.filter_append, filter_later_nil (List.pairwise_append.mp s).2.1 h, List.append_nil]

theorem recAt_own {P l : List Record} {x : Record} (s : InOrder p (P ++ x :: l)) :
    recAt p (P ++ x :: l) (p.subWindow x.slot) = some x := by
  have rest : l.filter (fun r => decide (p.subWindow r.slot ≤ p.subWindow x.slot)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    have := (List.pairwise_cons.mp (List.pairwise_append.mp s).2.1).1 r hr
    simp only [decide_eq_true_eq]; omega
  unfold recAt
  rw [List.filter_append, List.filter_cons, ite_eq_left (by simp), rest, getLast?_append_cons]
  rfl

theorem recAt_mem {l : List Record} {j : Nat} {r : Record} (h : recAt p l j = some r) : r ∈ l := by
  unfold recAt at h
  obtain ⟨ys, e⟩ := List.getLast?_eq_some_iff.mp h
  have : r ∈ l.filter (fun r => decide (p.subWindow r.slot ≤ j)) := by rw [e]; simp
  exact (List.mem_filter.mp this).1

theorem not_mem_before {P l : List Record} {x : Record} (s : InOrder p (P ++ x :: l)) : x ∉ P := fun h => by
  have := (List.pairwise_append.mp s).2.2 x h x (by simp)
  omega

theorem recAt_differ_at {P la lb : List Record} {x y : Record} (sa : InOrder p (P ++ x :: la))
    (sb : InOrder p (P ++ y :: lb)) (ne : x ≠ y) (h : p.subWindow x.slot ≤ p.subWindow y.slot) :
    recAt p (P ++ x :: la) (p.subWindow x.slot) ≠ recAt p (P ++ y :: lb) (p.subWindow x.slot) := by
  rw [recAt_own sa]
  intro e
  by_cases q : p.subWindow x.slot = p.subWindow y.slot
  · rw [q, recAt_own sb] at e
    exact ne (Option.some.inj e)
  · rw [recAt_before sb (by omega)] at e
    exact not_mem_before sa (recAt_mem e.symm)

/-- **Two lists in order that part after `P`**: they have the same record at every boundary before the earlier of the
two sub-windows where they part, and different ones at it. -/
theorem recAt_fork {P la lb : List Record} {x y : Record} (sa : InOrder p (P ++ x :: la))
    (sb : InOrder p (P ++ y :: lb)) (ne : x ≠ y) :
    (∀ j, j < min (p.subWindow x.slot) (p.subWindow y.slot) → recAt p (P ++ x :: la) j = recAt p (P ++ y :: lb) j) ∧
      recAt p (P ++ x :: la) (min (p.subWindow x.slot) (p.subWindow y.slot)) ≠
        recAt p (P ++ y :: lb) (min (p.subWindow x.slot) (p.subWindow y.slot)) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [recAt_before sa (by omega), recAt_before sb (by omega)]
  · by_cases h : p.subWindow x.slot ≤ p.subWindow y.slot
    · rw [Nat.min_eq_left h]; exact recAt_differ_at sa sb ne h
    · rw [Nat.min_eq_right (by omega)]; exact (recAt_differ_at sb sa (Ne.symm ne) (by omega)).symm

/-- The records before a shown part do not matter at a boundary the shown part reaches. -/
theorem recAt_shown {P l : List Record} {x : Record} {j : Nat} (h : p.subWindow x.slot ≤ j) :
    recAt p (P ++ x :: l) j = recAt p (x :: l) j := by
  unfold recAt
  rw [List.filter_append, List.filter_cons, ite_eq_left (by simpa using h), getLast?_append_cons]

end

/-! ## What a certificate that checks shows -/

section
variable {p : Params} {H : Comp} {Q : Asked} {seed stakes hash : Dg} {bsA bsB : List Block} {a b : Tip} {c : ForkCert}

theorem headD_cons_tail (l : List Record) (d : Record) : l ++ [d] = (l ++ [d]).headD d :: (l ++ [d]).tail := by
  cases l <;> rfl

/-- The parts of `check`. -/
theorem ForkCert.check_iff : c.check H a b = true ↔
    ((∀ r ∈ c.shared ++ c.left, r.fits = true) ∧ (∀ r ∈ c.shared ++ c.right, r.fits = true) ∧ a.mark.fits = true ∧
      b.mark.fits = true) ∧
    chainFrom H c.before ((c.shared ++ c.left).map (Record.leaf H)) = a.summary.boundaries ∧
    chainFrom H c.before ((c.shared ++ c.right).map (Record.leaf H)) = b.summary.boundaries ∧
    (c.shared = [] → c.before = Dg.zero) ∧ c.firstLeft a ≠ c.firstRight b := by
  simp only [ForkCert.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, ne_eq, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
  by_cases e : c.shared = [] <;> simp [e]

/-- **Both chains' records are the shown ones after a common part**, and with nothing shared the shown ones are whole. -/
theorem ForkCert.splits (nb : ¬ Broken H Q) (fa : Follows p H Q seed stakes hash bsA a)
    (fb : Follows p H Q seed stakes hash bsB b) (q : c.Hashed H Q) (ok : c.check H a b = true) :
    ∃ P, recordsFrom p 1 0 bsA = P ++ (c.shared ++ c.left) ∧ recordsFrom p 1 0 bsB = P ++ (c.shared ++ c.right) ∧
      (c.shared = [] → P = []) := by
  obtain ⟨⟨fl, fr, _, _⟩, ea, eb, whole, _⟩ := ForkCert.check_iff.mp ok
  have ra := fa.recorded
  have rb := fb.recorded
  obtain ⟨PA, hA, dA⟩ := records_suffix nb ⟨q.left, fun r hr => q.hashed r (by
    rcases List.mem_append.mp hr with h | h <;> simp [h]), fl⟩ ra (ea.trans fa.digest)
  obtain ⟨PB, hB, dB⟩ := records_suffix nb ⟨q.right, fun r hr => q.hashed r (by
    rcases List.mem_append.mp hr with h | h <;> simp [h]), fr⟩ rb (eb.trans fb.digest)
  have cA : ChainIn H Q Dg.zero (PA.map (Record.leaf H)) := by
    have := ra.chained; rw [hA, List.map_append] at this; exact (ChainIn.append.1 this).1
  have cB : ChainIn H Q Dg.zero (PB.map (Record.leaf H)) := by
    have := rb.chained; rw [hB, List.map_append] at this; exact (ChainIn.append.1 this).1
  have same : PA = PB := leaves_inj nb
    (fun r hr => ⟨ra.hashed r (by rw [hA]; simp [hr]), ra.fit r (by rw [hA]; simp [hr])⟩)
    (fun r hr => ⟨rb.hashed r (by rw [hB]; simp [hr]), rb.fit r (by rw [hB]; simp [hr])⟩)
    (chain_eq nb cA cB (dA.trans dB.symm))
  subst same
  refine ⟨PA, hA, hB, fun e => ?_⟩
  have z := chain_eq (m := []) nb cA trivial (dA.trans (whole e))
  simpa using z

/-- The two chains' records, as lists that part. -/
theorem ForkCert.parted (nb : ¬ Broken H Q) (fa : Follows p H Q seed stakes hash bsA a)
    (fb : Follows p H Q seed stakes hash bsB b) (q : c.Hashed H Q) (ok : c.check H a b = true) :
    ∃ P la lb, marksFrom p a.hash 1 0 bsA = P ++ c.shared ++ c.firstLeft a :: la ∧
      marksFrom p b.hash 1 0 bsB = P ++ c.shared ++ c.firstRight b :: lb ∧ (c.shared = [] → P = []) ∧
      c.marksLeft a = c.shared ++ c.firstLeft a :: la ∧ c.marksRight b = c.shared ++ c.firstRight b :: lb := by
  obtain ⟨P, hA, hB, whole⟩ := ForkCert.splits nb fa fb q ok
  refine ⟨P, (c.left ++ [a.mark]).tail, (c.right ++ [b.mark]).tail, ?_, ?_, whole, ?_, ?_⟩
  · rw [fa.marks, hA, ForkCert.firstLeft, ← headD_cons_tail]; simp
  · rw [fb.marks, hB, ForkCert.firstRight, ← headD_cons_tail]; simp
  · rw [ForkCert.marksLeft, ForkCert.firstLeft, ← headD_cons_tail]
  · rw [ForkCert.marksRight, ForkCert.firstRight, ← headD_cons_tail]

/-- **The fork is where the certificate says, whoever made it.** Of two chains whose tips these are, the records agree
at every boundary before `forkAt` and differ at it. A record at a boundary is the hash, the length and the slot of the
chain's last block before it, so the chains hold the same block at each of those boundaries, and different ones at
this. -/
theorem ForkCert.fork_point (nb : ¬ Broken H Q) (fa : Follows p H Q seed stakes hash bsA a)
    (fb : Follows p H Q seed stakes hash bsB b) (q : c.Hashed H Q) (ok : c.check H a b = true) :
    (∀ j, j < c.forkAt p a b → recAt p (marksFrom p a.hash 1 0 bsA) j = recAt p (marksFrom p b.hash 1 0 bsB) j) ∧
      recAt p (marksFrom p a.hash 1 0 bsA) (c.forkAt p a b) ≠ recAt p (marksFrom p b.hash 1 0 bsB) (c.forkAt p a b) := by
  obtain ⟨P, la, lb, hA, hB, _, _, _⟩ := ForkCert.parted nb fa fb q ok
  have sa := marks_sorted p a.hash bsA 1 0 fa.ascending
  have sb := marks_sorted p b.hash bsB 1 0 fb.ascending
  rw [hA] at sa ⊢
  rw [hB] at sb ⊢
  exact recAt_fork sa sb (ForkCert.check_iff.mp ok).2.2.2.2

/-- Two certificates for one pair of tips name one sub-window. -/
theorem ForkCert.forkAt_unique (nb : ¬ Broken H Q) (fa : Follows p H Q seed stakes hash bsA a)
    (fb : Follows p H Q seed stakes hash bsB b) {c' : ForkCert} (q : c.Hashed H Q) (ok : c.check H a b = true)
    (q' : c'.Hashed H Q) (ok' : c'.check H a b = true) : c.forkAt p a b = c'.forkAt p a b := by
  have h := ForkCert.fork_point nb fa fb q ok
  have h' := ForkCert.fork_point nb fa fb q' ok'
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt fun lt => h'.2 (h.1 _ lt)
  · exact Nat.le_of_not_lt fun lt => h.2 (h'.1 _ lt)

/-- From the fork on, the shown records count as the whole chain's do. -/
theorem ForkCert.countAt_left (nb : ¬ Broken H Q) (fa : Follows p H Q seed stakes hash bsA a)
    (fb : Follows p H Q seed stakes hash bsB b) (q : c.Hashed H Q) (ok : c.check H a b = true) {j : Nat}
    (hj : c.forkAt p a b ≤ j) :
    countAt p (c.marksLeft a) j = 1 + blocksIn (bsA.map Block.slot) 0 ((j + 1) * p.subWindowSlots) ∧
      countAt p (c.marksRight b) j = 1 + blocksIn (bsB.map Block.slot) 0 ((j + 1) * p.subWindowSlots) := by
  obtain ⟨P, la, lb, hA, hB, whole, mA, mB⟩ := ForkCert.parted nb fa fb q ok
  have sa := marks_sorted p a.hash bsA 1 0 fa.ascending
  have sb := marks_sorted p b.hash bsB 1 0 fb.ascending
  have zero : p.subWindow 0 ≤ j := by simp [Params.subWindow]
  have cA := countAt_marks p a.hash bsA 1 0 j fa.ascending zero
  have cB := countAt_marks p b.hash bsB 1 0 j fb.ascending zero
  rw [hA] at sa cA
  rw [hB] at sb cB
  rw [mA, mB, ← cA, ← cB]
  unfold ForkCert.forkAt at hj
  cases hs : c.shared with
  | nil => rw [whole hs]; simp
  | cons s rest =>
    rw [hs] at sa sb
    have ha : p.subWindow s.slot < p.subWindow (c.firstLeft a).slot :=
      (List.pairwise_append.mp sa).2.2 s (by simp) _ (by simp)
    have hb : p.subWindow s.slot < p.subWindow (c.firstRight b).slot :=
      (List.pairwise_append.mp sb).2.2 s (by simp) _ (by simp)
    have le : p.subWindow s.slot ≤ j := by omega
    unfold countAt
    constructor
    · rw [show P ++ s :: rest ++ c.firstLeft a :: la = P ++ s :: (rest ++ c.firstLeft a :: la) by simp,
        recAt_shown le]; rfl
    · rw [show P ++ s :: rest ++ c.firstRight b :: lb = P ++ s :: (rest ++ c.firstRight b :: lb) by simp,
        recAt_shown le]; rfl

/-- **What the certificate counts are the blocks of the two chains in the window.** -/
theorem ForkCert.counts (nb : ¬ Broken H Q) (fa : Follows p H Q seed stakes hash bsA a)
    (fb : Follows p H Q seed stakes hash bsB b) (q : c.Hashed H Q) (ok : c.check H a b = true) :
    c.countLeft p a b = blocksIn (bsA.map Block.slot) (c.windowStart p a b) (c.windowEnd p a b) ∧
      c.countRight p a b = blocksIn (bsB.map Block.slot) (c.windowStart p a b) (c.windowEnd p a b) := by
  have l := ForkCert.countAt_left nb fa fb q ok (j := c.lo p a b) (Nat.le_add_right _ _)
  have h := ForkCert.countAt_left nb fa fb q ok (j := c.hi p a b)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have le : (c.lo p a b + 1) * p.subWindowSlots ≤ (c.hi p a b + 1) * p.subWindowSlots :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_add_right _ _) 1)
  have sA := blocksIn_split (bsA.map Block.slot) (Nat.zero_le _) le
  have sB := blocksIn_split (bsB.map Block.slot) (Nat.zero_le _) le
  unfold ForkCert.countLeft ForkCert.countRight ForkCert.windowStart ForkCert.windowEnd
  omega

/-- **The rule is the comparison of Ouroboros Genesis.** For tips of two chains that parted long ago, with a
certificate that checks: `a` is better exactly when it has more blocks than `b` in the window after the fork, and
with equally many by the tie rule. -/
theorem better_long_iff (nb : ¬ Broken H Q) (fa : Follows p H Q seed stakes hash bsA a)
    (fb : Follows p H Q seed stakes hash bsB b) (q : c.Hashed H Q) (ok : c.check H a b = true) {now : Nat}
    (long : shortRange p now a b = false) :
    betterWith p H now a b c = true ↔
      blocksIn (bsB.map Block.slot) (c.windowStart p a b) (c.windowEnd p a b) <
          blocksIn (bsA.map Block.slot) (c.windowStart p a b) (c.windowEnd p a b) ∨
        blocksIn (bsB.map Block.slot) (c.windowStart p a b) (c.windowEnd p a b) =
          blocksIn (bsA.map Block.slot) (c.windowStart p a b) (c.windowEnd p a b) ∧ tieRank b < tieRank a := by
  obtain ⟨l, r⟩ := ForkCert.counts nb fa fb q ok
  simp [betterWith, long, ok, ForkCert.prefers, l, r]

end

/-! ## The same records, the other way round -/

section
variable {p : Params} {H : Comp} {c : ForkCert} {a b : Tip}

theorem ForkCert.swap_check : c.swap.check H b a = c.check H a b := by
  rw [Bool.eq_iff_iff, ForkCert.check_iff, ForkCert.check_iff]
  simp only [ForkCert.swap, ForkCert.firstLeft, ForkCert.firstRight]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩; exact ⟨⟨h2, h1, h4, h3⟩, h6, h5, h7, Ne.symm h8⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩; exact ⟨⟨h2, h1, h4, h3⟩, h6, h5, h7, Ne.symm h8⟩

theorem ForkCert.swap_counts : c.swap.countLeft p b a = c.countRight p a b ∧ c.swap.countRight p b a = c.countLeft p a b := by
  simp [ForkCert.swap, ForkCert.countLeft, ForkCert.countRight, ForkCert.marksLeft, ForkCert.marksRight, ForkCert.hi,
    ForkCert.lo, ForkCert.forkAt, ForkCert.firstLeft, ForkCert.firstRight, Nat.min_comm]

theorem ForkCert.Hashed.swap {Q : Asked} (q : c.Hashed H Q) : c.swap.Hashed H Q :=
  ⟨q.right, q.left, fun r hr => q.hashed r (by
    simp only [ForkCert.swap, List.mem_append] at hr ⊢
    rcases hr with (h | h) | h <;> simp [h])⟩

end

/-! ## One verdict -/

section
variable {p : Params} {H : Comp} {Q : Asked} {seed stakes hash : Dg} {bsA bsB : List Block} {a b : Tip}

/-- **No two certificates give two verdicts.** If `a` is better than `b` with one, `b` is not better than `a` with any
other. -/
theorem betterWith_asymm (nb : ¬ Broken H Q) (fa : Follows p H Q seed stakes hash bsA a)
    (fb : Follows p H Q seed stakes hash bsB b) {c c' : ForkCert} (q : c.Hashed H Q) (q' : c'.Hashed H Q) {now : Nat}
    (h : betterWith p H now a b c = true) : betterWith p H now b a c' = false := by
  rw [Bool.eq_false_iff]
  intro h'
  cases hs : shortRange p now a b with
  | true =>
    have hs' : shortRange p now b a = true := by rw [shortRange_symm]; exact hs
    simp only [betterWith, hs, hs', ite_true, decide_eq_true_eq] at h h'
    omega
  | false =>
    have hs' : shortRange p now b a = false := by rw [shortRange_symm]; exact hs
    have ok : c.check H a b = true := by
      simp only [betterWith, hs, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h; exact h.1
    have ok' : c'.check H b a = true := by
      simp only [betterWith, hs', Bool.false_eq_true, ite_false, Bool.and_eq_true] at h'; exact h'.1
    have e : c'.forkAt p b a = c.forkAt p a b := by
      rw [ForkCert.forkAt_unique nb fa fb q ok q'.swap (ForkCert.swap_check.trans ok')]
      simp [ForkCert.forkAt, ForkCert.swap, ForkCert.firstLeft, ForkCert.firstRight, Nat.min_comm]
    have w1 : c'.windowStart p b a = c.windowStart p a b := by simp [ForkCert.windowStart, ForkCert.lo, e]
    have w2 : c'.windowEnd p b a = c.windowEnd p a b := by simp [ForkCert.windowEnd, ForkCert.hi, ForkCert.lo, e]
    rw [better_long_iff nb fa fb q ok hs] at h
    rw [better_long_iff nb fb fa q' ok' hs', w1, w2] at h'
    omega

theorem blocksIn_from (l : List Nat) (a b : Nat) : blocksIn (l.filter fun t => decide (a ≤ t)) a b = blocksIn l a b := by
  unfold blocksIn
  rw [List.countP_filter]
  refine List.countP_congr fun t _ => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- **Nothing before the fork enters.** Take two pairs of chains that fork in the same sub-window and have the same
blocks from the first slot of the window on, whatever their histories before: a weak stretch in one, none in the other.
The rule gives the same verdict on both pairs. -/
theorem verdict_ignores_history (nb : ¬ Broken H Q) {seed' stakes' hash' : Dg} {bsA' bsB' : List Block} {a' b' : Tip}
    {c c' : ForkCert} {now now' : Nat}
    (fa : Follows p H Q seed stakes hash bsA a) (fb : Follows p H Q seed stakes hash bsB b) (q : c.Hashed H Q)
    (ok : c.check H a b = true) (long : shortRange p now a b = false)
    (fa' : Follows p H Q seed' stakes' hash' bsA' a') (fb' : Follows p H Q seed' stakes' hash' bsB' b')
    (q' : c'.Hashed H Q) (ok' : c'.check H a' b' = true) (long' : shortRange p now' a' b' = false)
    (fork : c.forkAt p a b = c'.forkAt p a' b')
    (left : (bsA.map Block.slot).filter (fun t => decide (c.windowStart p a b ≤ t)) =
      (bsA'.map Block.slot).filter (fun t => decide (c.windowStart p a b ≤ t)))
    (right : (bsB.map Block.slot).filter (fun t => decide (c.windowStart p a b ≤ t)) =
      (bsB'.map Block.slot).filter (fun t => decide (c.windowStart p a b ≤ t)))
    (tie : tieRank b < tieRank a ↔ tieRank b' < tieRank a') :
    betterWith p H now a b c = betterWith p H now' a' b' c' := by
  have w1 : c'.windowStart p a' b' = c.windowStart p a b := by simp [ForkCert.windowStart, ForkCert.lo, fork]
  have w2 : c'.windowEnd p a' b' = c.windowEnd p a b := by simp [ForkCert.windowEnd, ForkCert.hi, ForkCert.lo, fork]
  rw [Bool.eq_iff_iff, better_long_iff nb fa fb q ok long, better_long_iff nb fa' fb' q' ok' long', w1, w2,
    ← blocksIn_from (bsA.map Block.slot), ← blocksIn_from (bsB.map Block.slot), ← blocksIn_from (bsA'.map Block.slot),
    ← blocksIn_from (bsB'.map Block.slot), left, right, tie]

/-! ## The honest chain -/

/-- **A chain with more blocks in the window than the slots won off the rules there beats the fork.** The fork's blocks
in the window are in slots won by producers off the rules; of its blocks before the window, in the sub-window of the
fork and the stretch passed over, nothing is asked: honest producers may have made them. Nothing is asked of either
chain outside the window. -/
theorem honest_chain_beats_fork_shown (nb : ¬ Broken H Q) {ps : List Producer} {total now : Nat} {c : ForkCert}
    (fa : Follows p H Q seed stakes hash bsA a) (fb : Follows p H Q seed stakes hash bsB b) (q : c.Hashed H Q)
    (ok : c.check H a b = true) (long : shortRange p now a b = false)
    (slots : ∀ x ∈ bsB, c.windowStart p a b ≤ x.slot → x.slot < c.windowEnd p a b → won ps total false x.slot = true)
    (more : slotsIn (won ps total false) (c.windowStart p a b) (c.windowEnd p a b) <
      blocksIn (bsA.map Block.slot) (c.windowStart p a b) (c.windowEnd p a b)) :
    betterWith p H now a b c = true := by
  rw [better_long_iff nb fa fb q ok long]
  have : blocksIn (bsB.map Block.slot) (c.windowStart p a b) (c.windowEnd p a b) ≤
      slotsIn (won ps total false) (c.windowStart p a b) (c.windowEnd p a b) := by
    refine blocksIn_le_slotsIn (List.pairwise_cons.mp (ascending_pairwise fb.ascending)).2 fun t ht h1 h2 => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    exact slots x hx h1 h2
  omega

/-- The same from the slots won: honest producers won more isolated slots in the window than the others won slots, and
the chain holds the blocks of those. -/
theorem margin_beats_fork_shown (nb : ¬ Broken H Q) {ps : List Producer} {total delay now : Nat} {c : ForkCert}
    (fa : Follows p H Q seed stakes hash bsA a) (fb : Follows p H Q seed stakes hash bsB b) (q : c.Hashed H Q)
    (ok : c.check H a b = true) (long : shortRange p now a b = false)
    (slots : ∀ x ∈ bsB, c.windowStart p a b ≤ x.slot → x.slot < c.windowEnd p a b → won ps total false x.slot = true)
    (margin : slotsIn (won ps total false) (c.windowStart p a b) (c.windowEnd p a b) <
      slotsIn (isolated delay (won ps total true)) (c.windowStart p a b) (c.windowEnd p a b))
    (kept : ∀ t, c.windowStart p a b ≤ t → t < c.windowEnd p a b → isolated delay (won ps total true) t = true →
      t ∈ bsA.map Block.slot) :
    betterWith p H now a b c = true :=
  honest_chain_beats_fork_shown nb fa fb q ok long slots (Nat.lt_of_lt_of_le margin (slotsIn_le_blocksIn kept))

/-! ## From the summaries alone -/

theorem blocksIn_mono (l : List Nat) {a b c d : Nat} (h₁ : c ≤ a) (h₂ : b ≤ d) : blocksIn l a b ≤ blocksIn l c d := by
  refine List.countP_mono_left fun t _ ht => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
  omega

/-- **A chain's least window density is at most its blocks in the window after a fork**, once the window is over and if
it is no shorter than the windows the density is taken over. -/
theorem density_le_fork_window {c : ForkCert} {now : Nat} (fa : Follows p H Q seed stakes hash bsA a)
    (last : a.summary.globalSlot ≤ now) (measured : p.graceSubWindows ≤ c.lo p a b + 1)
    (over : c.lo p a b + 1 + windowLen ≤ p.subWindow now) (wide : windowLen ≤ p.forkSubWindows) :
    densityAt p a.summary now ≤ blocksIn (bsA.map Block.slot) (c.windowStart p a b) (c.windowEnd p a b) := by
  rw [fa.replays] at last ⊢
  rw [densityAt_eq_historical p H seed stakes hash bsA fa.ascending last]
  refine Nat.le_trans (historicalMin_le measured over) ?_
  rw [windowCount_interval]
  have pos := p.subWindowSlots_pos
  have step : 0 < (c.lo p a b + 1) * p.subWindowSlots := Nat.mul_pos (Nat.succ_pos _) pos
  have e : (0 :: bsA.map Block.slot).countP (fun t => decide ((c.lo p a b + 1) * p.subWindowSlots ≤ t) &&
      decide (t < (c.lo p a b + 1) * p.subWindowSlots + p.fullDensity)) =
      blocksIn (bsA.map Block.slot) ((c.lo p a b + 1) * p.subWindowSlots)
        ((c.lo p a b + 1) * p.subWindowSlots + p.fullDensity) := by
    rw [List.countP_cons, ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]; rfl
  rw [e]
  refine blocksIn_mono _ (Nat.le_refl _) ?_
  unfold ForkCert.windowEnd ForkCert.hi Params.fullDensity
  have : windowLen * p.subWindowSlots ≤ p.forkSubWindows * p.subWindowSlots := Nat.mul_le_mul_right _ wide
  have e2 : (c.lo p a b + p.forkSubWindows + 1) * p.subWindowSlots =
      (c.lo p a b + 1) * p.subWindowSlots + p.forkSubWindows * p.subWindowSlots := by
    rw [show c.lo p a b + p.forkSubWindows + 1 = c.lo p a b + 1 + p.forkSubWindows by omega, Nat.add_mul]
  rw [e2]
  omega

/-- **Where the old margin holds, both rules choose the same chain.** A reader whose chain's summary shows a density
above the slots won off the rules in the window needs nothing more of its own chain: the rule from the fork prefers
it, as the rule from the summaries does (`honest_chain_beats_long_range_fork`). A chain whose density has fallen, by a
weak stretch anywhere in its past, is the one that needs its records. -/
theorem dense_chain_beats_fork_shown (nb : ¬ Broken H Q) {ps : List Producer} {total now : Nat} {c : ForkCert}
    (fa : Follows p H Q seed stakes hash bsA a) (fb : Follows p H Q seed stakes hash bsB b) (q : c.Hashed H Q)
    (ok : c.check H a b = true) (long : shortRange p now a b = false)
    (slots : ∀ x ∈ bsB, c.windowStart p a b ≤ x.slot → x.slot < c.windowEnd p a b → won ps total false x.slot = true)
    (last : a.summary.globalSlot ≤ now) (measured : p.graceSubWindows ≤ c.lo p a b + 1)
    (over : c.lo p a b + 1 + windowLen ≤ p.subWindow now) (wide : windowLen ≤ p.forkSubWindows)
    (sparse : slotsIn (won ps total false) (c.windowStart p a b) (c.windowEnd p a b) < densityAt p a.summary now) :
    betterWith p H now a b c = true :=
  honest_chain_beats_fork_shown nb fa fb q ok long slots
    (Nat.lt_of_lt_of_le sparse (density_le_fork_window fa last measured over wide))

end

/-! ## One seed

"For R/3 slots following the fork, the epoch randomness and leader selection distributions are guaranteed to be
unskewed. However, in the slots following the R/3 slots, no such guarantee can be placed on the distribution in the
dishonest chain" (Ouroboros Samasika, section 7.2). The window compared lies inside those slots when
`(1 + settleSubWindows + forkSubWindows) * subWindowSlots` is at most the slots that follow an epoch's cutoff. -/

/-- A block later than slot `B` and of an earlier epoch than a block that is within the slots after a cutoff of `B`: it
is past its own epoch's cutoff. -/
theorem late_before_window {p : Params} {B e x t : Nat} (hx : B < x) (ht : t ≤ B + (p.slotsPerEpoch - p.seedCutoff))
    (et : p.epochOf t = e) (ex : p.epochOf x ≠ e) (le : x ≤ t) : p.inSeedRange x = false := by
  have R := p.slotsPerEpoch_pos
  have C := p.seedCutoff_le
  have h1 : e * p.slotsPerEpoch ≤ t := by rw [← et]; exact Nat.div_mul_le_self _ _
  have h2 : p.epochOf x < e := by
    have := Nat.div_le_div_right (c := p.slotsPerEpoch) le
    unfold Params.epochOf at et ex ⊢; omega
  have h3 : x < e * p.slotsPerEpoch := (Nat.div_lt_iff_lt_mul R).mp h2
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [Nat.add_mul, Nat.one_mul] at h1 h3
  exact (pastCutoff_of_slot (p := p) (e := e') (b := ⟨x, Dg.zero, Dg.zero, Dg.zero⟩)
    (by show e' * p.slotsPerEpoch + p.seedCutoff ≤ x; omega)
    (by show x < (e' + 1) * p.slotsPerEpoch; rw [Nat.add_mul, Nat.one_mul]; omega)).2

/-- Where the seed of epoch `e`'s blocks is, in a state: in place, or still the one being gathered. -/
def SeedSet (e : Nat) (T : Dg) (u : SamasikaSummary) : Prop :=
  (u.epoch = e ∧ u.seedEta = T) ∨ (u.epoch ≠ e ∧ u.nextSeedEta = T)

theorem seedSet_replay {p : Params} {mix : Dg → Dg → Dg} {e : Nat} {T : Dg} : ∀ (xs : List Block) (u : SamasikaSummary),
    u.epoch = p.epochOf u.globalSlot → Ascending u.globalSlot xs →
    (∀ x ∈ xs, p.epochOf x.slot ≤ e ∧ (p.epochOf x.slot = e ∨ p.inSeedRange x.slot = false)) →
    SeedSet e T u → SeedSet e T (replay p mix u xs)
  | [], _, _, _, _, h => h
  | x :: xs, u, hu, asc, hx, h => by
    obtain ⟨le, late⟩ := hx x (by simp)
    have up : p.epochOf u.globalSlot ≤ p.epochOf x.slot := Nat.div_le_div_right (Nat.le_of_lt asc.1)
    refine seedSet_replay xs (step p mix u x) rfl asc.2 (fun y hy => hx y (by simp [hy])) ?_
    have ep : (step p mix u x).epoch = p.epochOf x.slot := rfl
    have sd : (step p mix u x).seedEta = if p.epochOf x.slot ≠ u.epoch then u.nextSeedEta else u.seedEta := rfl
    have nx : (step p mix u x).nextSeedEta = if p.inSeedRange x.slot then mix u.nextSeedEta x.vrfOut else u.nextSeedEta := rfl
    rcases h with ⟨he, hT⟩ | ⟨he, hT⟩
    · have same : p.epochOf x.slot = u.epoch := by omega
      exact .inl ⟨by rw [ep]; omega, by rw [sd, ite_eq_right (by simp [same]), hT]⟩
    · by_cases c : p.epochOf x.slot = e
      · exact .inl ⟨by rw [ep, c], by rw [sd, ite_eq_left (by omega), hT]⟩
      · have off := late.resolve_left c
        exact .inr ⟨by rw [ep]; exact c, by rw [nx, off]; simpa using hT⟩

/-- **Every block in the window is drawn with a seed fixed before the fork.** From a state `s` no later than slot `B`,
let a chain continue with any blocks later than `B`. A block of it that is within the slots after a cutoff of `B` is
drawn with the seed that `s` already holds for its epoch: two chains that share `s` and part after `B` draw the slots of
the window with the same seeds, whatever blocks either makes on the way. -/
theorem fork_window_one_seed {p : Params} {mix : Dg → Dg → Dg} {s : SamasikaSummary} {pre : List Block} {b : Block}
    {B : Nat} (hs : s.epoch = p.epochOf s.globalSlot) (asc : Ascending s.globalSlot (pre ++ [b]))
    (after : ∀ x ∈ pre, B < x.slot) (within : b.slot ≤ B + (p.slotsPerEpoch - p.seedCutoff)) :
    (replay p mix s (pre ++ [b])).seedEta = if s.epoch = p.epochOf b.slot then s.seedEta else s.nextSeedEta := by
  have order := (List.pairwise_cons.mp (ascending_pairwise asc)).2
  rw [List.map_append, List.pairwise_append] at order
  have before : ∀ x ∈ pre, x.slot < b.slot := fun x hx => order.2.2 x.slot (List.mem_map_of_mem hx) b.slot (by simp)
  have start : SeedSet (p.epochOf b.slot) (if s.epoch = p.epochOf b.slot then s.seedEta else s.nextSeedEta) s := by
    by_cases c : s.epoch = p.epochOf b.slot
    · exact .inl ⟨c, by rw [ite_eq_left c]⟩
    · exact .inr ⟨c, by rw [ite_eq_right c]⟩
  have last : (replay p mix s (pre ++ [b])).epoch = p.epochOf b.slot := by rw [replay_append]; rfl
  rcases seedSet_replay (p := p) (mix := mix) (pre ++ [b]) s hs asc (fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · have lt := before x h
      refine ⟨Nat.div_le_div_right (Nat.le_of_lt lt), ?_⟩
      by_cases c : p.epochOf x.slot = p.epochOf b.slot
      · exact .inl c
      · exact .inr (late_before_window (after x h) within rfl c (Nat.le_of_lt lt))
    · rw [List.mem_singleton.mp h]; exact ⟨Nat.le_refl _, .inl rfl⟩) start with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exact absurd last h

/-- With `ssqParams` the window ends within the slots that follow a cutoff of the fork's sub-window. -/
theorem ssq_fork_window_fits : (1 + ssqParams.settleSubWindows + ssqParams.forkSubWindows) * ssqParams.subWindowSlots ≤
    ssqParams.slotsPerEpoch - ssqParams.seedCutoff := by decide

/-! ## A checkpoint

A header settled where nobody can rewrite it (for SolanaSquared, on Solana) is a checkpoint: its `boundaries` digest
names the chain's blocks at every boundary up to it. A reader that has it refuses every tip whose records do not go on
from that digest. -/

/-- The tip `t` goes on from the records under the digest `x`: it is shown records that chain from `x` to its own. -/
def Extends (H : Comp) (Q : Asked) (x : Dg) (t : Tip) : Prop :=
  ∃ l, Recorded H Q x l ∧ chainFrom H x (l.map (Record.leaf H)) = t.summary.boundaries

section
variable {p : Params} {H : Comp} {Q : Asked} {seed stakes hash : Dg} {bsA bsB : List Block} {a b : Tip} {c : ForkCert}

/-- A tip that goes on from a checkpoint has the checkpoint's records first. -/
theorem Extends.records (nb : ¬ Broken H Q) (fb : Follows p H Q seed stakes hash bsB b) {P : List Record}
    (cp : Recorded H Q Dg.zero P) (e : Extends H Q (chain H (P.map (Record.leaf H))) b) :
    ∃ rest, recordsFrom p 1 0 bsB = P ++ rest := by
  obtain ⟨l, hl, el⟩ := e
  have rb := fb.recorded
  obtain ⟨P', hP', dP'⟩ := records_suffix nb hl rb (el.trans fb.digest)
  have cP' : ChainIn H Q Dg.zero (P'.map (Record.leaf H)) := by
    have := rb.chained; rw [hP', List.map_append] at this; exact (ChainIn.append.1 this).1
  have same : P' = P := leaves_inj nb
    (fun r hr => ⟨rb.hashed r (by rw [hP']; simp [hr]), rb.fit r (by rw [hP']; simp [hr])⟩)
    (fun r hr => ⟨cp.hashed r hr, cp.fit r hr⟩) (chain_eq nb cP' cp.chained dP')
  exact ⟨l, by rw [hP', same]⟩

/-- Two lists that begin with `P` and part at `x` and `y` after `C`: `P` is within `C`. -/
theorem prefix_of_parted {P C la lb ra rb : List Record} {x y : Record} (ne : x ≠ y) :
    P ++ ra = C ++ x :: la → P ++ rb = C ++ y :: lb → ∀ r ∈ P, r ∈ C := by
  induction P generalizing C with
  | nil => intro _ _ r hr; simp at hr
  | cons u P ih =>
    intro ha hb r hr
    cases C with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at ha hb
      exact absurd (ha.1.symm.trans hb.1) ne
    | cons v C =>
      simp only [List.cons_append, List.cons.injEq] at ha hb
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [ha.1]; simp
      · exact List.mem_cons_of_mem _ (ih ha.2 hb.2 r hr)

/-- **A fork between two tips that go on from a checkpoint is after every boundary the checkpoint records.** -/
theorem fork_after_checkpoint (nb : ¬ Broken H Q) (fa : Follows p H Q seed stakes hash bsA a)
    (fb : Follows p H Q seed stakes hash bsB b) (q : c.Hashed H Q) (ok : c.check H a b = true) {P : List Record}
    (hA : ∃ rest, recordsFrom p 1 0 bsA = P ++ rest) (hB : ∃ rest, recordsFrom p 1 0 bsB = P ++ rest) :
    ∀ r ∈ P, p.subWindow r.slot < c.forkAt p a b := by
  obtain ⟨P₀, la, lb, eA, eB, _, _, _⟩ := ForkCert.parted nb fa fb q ok
  obtain ⟨ra, hA⟩ := hA
  obtain ⟨rb, hB⟩ := hB
  have sa := marks_sorted p a.hash bsA 1 0 fa.ascending
  have sb := marks_sorted p b.hash bsB 1 0 fb.ascending
  rw [eA] at sa
  rw [eB] at sb
  rw [fa.marks, hA, List.append_assoc] at eA
  rw [fb.marks, hB, List.append_assoc] at eB
  intro r hr
  have mem := prefix_of_parted (ForkCert.check_iff.mp ok).2.2.2.2 eA eB r hr
  have h1 := (List.pairwise_append.mp sa).2.2 r mem (c.firstLeft a) (by simp)
  have h2 := (List.pairwise_append.mp sb).2.2 r mem (c.firstRight b) (by simp)
  unfold ForkCert.forkAt
  omega

/-- **A checkpoint and the count, together.** Let the honest tip `a` go on from a checkpoint's records `P`, and let `b`
be any other tip that parted from it long ago, with a certificate that checks. Either the checkpoint refuses `b`, or
`b` forks after every boundary the checkpoint records; and then `a` is better as soon as it has more blocks, in the one
window after that fork, than producers off the rules won slots there. No window before the checkpoint enters: neither a
weak one that both chains have, which the count passes, nor a weak one of the honest chain's own after an earlier fork,
which the checkpoint refuses. -/
theorem checkpoint_or_count (nb : ¬ Broken H Q) {ps : List Producer} {total now : Nat}
    (fa : Follows p H Q seed stakes hash bsA a) (fb : Follows p H Q seed stakes hash bsB b) (q : c.Hashed H Q)
    (ok : c.check H a b = true) (long : shortRange p now a b = false) {P : List Record} (cp : Recorded H Q Dg.zero P)
    (held : ∃ rest, recordsFrom p 1 0 bsA = P ++ rest) :
    ¬ Extends H Q (chain H (P.map (Record.leaf H))) b ∨
      (∀ r ∈ P, p.subWindow r.slot < c.forkAt p a b) ∧
        ((∀ x ∈ bsB, c.windowStart p a b ≤ x.slot → x.slot < c.windowEnd p a b → won ps total false x.slot = true) →
          slotsIn (won ps total false) (c.windowStart p a b) (c.windowEnd p a b) <
            blocksIn (bsA.map Block.slot) (c.windowStart p a b) (c.windowEnd p a b) →
          betterWith p H now a b c = true) := by
  by_cases e : Extends H Q (chain H (P.map (Record.leaf H))) b
  · exact .inr ⟨fork_after_checkpoint nb fa fb q ok held (e.records nb fb cp),
      fun slots more => honest_chain_beats_fork_shown nb fa fb q ok long slots more⟩
  · exact .inl e

end

/-! ## Two chains, and what goes wrong otherwise

Sub-windows of two slots (`toyParams`), one passed over after the fork's, ten compared. The two chains have the genesis
block and a block at slot 25: nothing for twelve sub-windows, so the least density of both is 0 for ever. They part in
sub-window 13. -/

/-- A compression function small enough to compute with. -/
def toyMix : Comp := fun x y =>
  ⟨x.a * 1000003#64 + y.a * 31#64 + y.b + 1#64, x.b + y.b * 7#64 + y.a, x.c + y.c, x.d + y.d⟩

/-- The hash of the block that chain `tag` has at `slot`. -/
def toyName (tag slot : Nat) : Dg := ⟨BitVec.ofNat 64 (tag * 1000 + slot), 0#64, 0#64, 1#64⟩

/-- Blocks at the given slots, each on the one before. -/
def toyBlocks : Dg → List (Nat × Nat) → List Block
  | _, [] => []
  | parent, (tag, t) :: l => ⟨t, Dg.zero, parent, Dg.zero⟩ :: toyBlocks (toyName tag t) l

def toyTip (l : List (Nat × Nat)) : Tip :=
  ⟨replay toyParams toyMix (genesis toyParams Dg.zero Dg.zero (toyName 0 0)) (toyBlocks (toyName 0 0) l),
    (l.getLast?.map fun x => toyName x.1 x.2).getD (toyName 0 0)⟩

def toyRecords (l : List (Nat × Nat)) : List Record := recordsFrom toyParams 1 0 (toyBlocks (toyName 0 0) l)

/-- The certificate of two chains' whole records: what they share, and the rest of each. -/
def ForkCert.between : List Record → List Record → ForkCert
  | x :: l, y :: m => if x = y then let c := ForkCert.between l m; { c with shared := x :: c.shared } else ⟨Dg.zero, [], x :: l, y :: m⟩
  | l, m => ⟨Dg.zero, [], l, m⟩

/-- The same from the last shared record on: the digest of the ones before it in their place. -/
def ForkCert.short (H : Comp) (c : ForkCert) : ForkCert :=
  match c.shared.getLast? with
  | none => c
  | some r => { c with before := chainFrom H c.before (c.shared.dropLast.map (Record.leaf H)), shared := [r] }

def toyHonest : List (Nat × Nat) := (0, 25) :: (List.range 38).map fun i => (1, 2 * i + 26)
def toyFork : List (Nat × Nat) := [(0, 25), (2, 27), (2, 31), (2, 35)] ++ (List.range 55).map fun i => (2, i + 46)

/-- **A weak window before the fork is passed.** These are the chains of `tooth_a_weak_window_before_the_fork`: from
their summaries the fork wins, being longer with both densities at 0. Their records show the fork in sub-window 13;
in the window of slots 30 to 49 the honest chain has 10 blocks and the fork 6, and the honest chain is better. The
certificate from the last shared record on says the same as the one of the whole records. -/
#tooth tooth_a_weak_window_before_the_fork_is_passed :
    let honest := toyTip toyHonest
    let fork := toyTip toyFork
    let c := ForkCert.between (toyRecords toyHonest) (toyRecords toyFork)
    let s := c.short toyMix
    shortRange toyParams 100 honest fork = false ∧ betterChain toyParams 100 fork honest = true ∧
      c.check toyMix honest fork = true ∧ c.forkAt toyParams honest fork = 13 ∧
      (c.windowStart toyParams honest fork, c.windowEnd toyParams honest fork) = (30, 50) ∧
      (c.countLeft toyParams honest fork, c.countRight toyParams honest fork) = (10, 6) ∧
      (blocksIn (toyHonest.map (·.2)) 30 50, blocksIn (toyFork.map (·.2)) 30 50) = (10, 6) ∧
      betterWith toyParams toyMix 100 honest fork c = true ∧ betterWith toyParams toyMix 100 fork honest c.swap = false ∧
      s.shared.length = 1 ∧ s.before ≠ Dg.zero ∧ s.check toyMix honest fork = true ∧
      betterWith toyParams toyMix 100 honest fork s = true := by decide +kernel

/-- **A record left out.** Without the shared record the left chain's count would start from nothing; such a
certificate does not check, and neither does one whose records are not the chain's. -/
#tooth tooth_a_certificate_without_its_shared_record :
    let honest := toyTip toyHonest
    let fork := toyTip toyFork
    let c := (ForkCert.between (toyRecords toyHonest) (toyRecords toyFork)).short toyMix
    let bare : ForkCert := { c with shared := [] }
    let padded : ForkCert := { c with right := c.right.map fun r => { r with length := r.length + 1 } }
    c.check toyMix honest fork = true ∧ bare.check toyMix honest fork = false ∧
      padded.check toyMix honest fork = false := by decide +kernel

/-- **An outage after the fork.** Here the honest chain has no block from slot 27 to slot 59: its own window after the
fork is the weak one, and the fork has more blocks in it. The rule prefers the fork, as the rule of Ouroboros Genesis
does. Such a fork is refused by a checkpoint, not by counting. -/
#tooth tooth_an_outage_after_the_fork :
    let honest := toyTip ([(0, 25), (1, 26)] ++ (List.range 21).map fun i => (1, 2 * i + 60))
    let fork := toyTip toyFork
    let c := ForkCert.between (toyRecords ([(0, 25), (1, 26)] ++ (List.range 21).map fun i => (1, 2 * i + 60)))
      (toyRecords toyFork)
    c.check toyMix honest fork = true ∧ c.forkAt toyParams honest fork = 13 ∧
      (c.countLeft toyParams honest fork, c.countRight toyParams honest fork) = (0, 6) ∧
      shortRange toyParams 100 honest fork = false ∧ betterWith toyParams toyMix 100 fork honest c.swap = true := by
  decide +kernel

/-- **The outage after the fork, with a checkpoint.** In `tooth_an_outage_after_the_fork` the count prefers the fork. A
header of the honest chain settled after the outage has four records; the honest tip's records go on from their
digest, and the fork's do not: its third record is already another. The checkpoint refuses it. -/
#tooth tooth_a_checkpoint_after_the_outage :
    let honest := [(0, 25), (1, 26)] ++ (List.range 21).map fun i => (1, 2 * i + 60)
    let settled := (toyRecords honest).take 4
    let x := chain toyMix (settled.map (Record.leaf toyMix))
    chainFrom toyMix x (((toyRecords honest).drop 4).map (Record.leaf toyMix)) = (toyTip honest).summary.boundaries ∧
      (toyRecords toyFork).take 2 = settled.take 2 ∧ (toyRecords toyFork).take 3 ≠ settled.take 3 ∧
      chain toyMix (((toyRecords toyFork).take 4).map (Record.leaf toyMix)) ≠ x := by decide +kernel

#assert_std_axioms tooth_a_checkpoint_after_the_outage
#assert_std_axioms fork_window_one_seed ssq_fork_window_fits Extends.records fork_after_checkpoint checkpoint_or_count
#assert_std_axioms ForkCert.splits ForkCert.fork_point ForkCert.forkAt_unique ForkCert.counts better_long_iff
  betterWith_asymm verdict_ignores_history honest_chain_beats_fork_shown margin_beats_fork_shown density_le_fork_window
  dense_chain_beats_fork_shown tooth_a_weak_window_before_the_fork_is_passed
  tooth_a_certificate_without_its_shared_record tooth_an_outage_after_the_fork

end PanZk.Zkvm.Samasika
