-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmLinks
import Dsig.Crypto.HiddenChain
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.SemVmHiddenLinks` — a hiding `sem_vm` proof: the trace is in the book's semantics, or the runs pass on few coins

`SemVm::verify_zk_inner` binds the commitment and its mask bank, then replays every coprocessor of
the trace through `ZkSlabVerifier::run_hidden`: the regions, fields and multipliers, the arena,
hash and exec pointer links (`build_zk_link`, `PointerLinkCo` bound with shared batches), the
adjacent link (`adjacent_co`), the permutations, the aligned link (`aligned_co_mode`), the
wiring, the channels and the Twist lanes. Each is `Dsig.Crypto.HiddenRun`'s hiding run of that
coprocessor's own `verify_in` (`Dsig.Crypto.HiddenChain.Co`), in that order, on one bank.

`SemVmLinks.links_book_sound` and `links_entry_sound`: when every link of a trace holds
(`Trace.LinksOk`), every enabled lane's record and the entry's are in `BookSem`.

* `SoundRun S Q cs X i`: run `i` of the proof is the hiding run of a verifier whose transparent
  run accepts every strategy on at most `X / |S|` of its coins.
* `LinkRuns`: for each link of the trace (the exec links of every width, the arena and hash links,
  each region's adjacent, static and table links, each aligned port), when the link does not hold
  some run of the proof is sound in that sense. This is the transparent soundness of the
  coprocessor that checks the link, at the layer `SemVmLinkChecks.trace_sound` leaves to its
  sum-checks and claim batches.
* `LinkRuns.ok_or_sound`: every link holds, or some run is sound.
* `hidden_trace_sound`: either every enabled lane's record (and the entry's) is in `BookSem`, or the
  hiding verifier accepts the runs of the proof on at most `(X + 1) / |S|` of all their coins
  (`chain_hidden_sound`), for a bank bound before the coins and any prover. The hiding mode costs
  the one product challenge of the sound run.
-/

namespace PanZk.Zkvm.SemVmLinks

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open Dsig.Piop Dsig.Piop.Twist Dsig.Crypto.HiddenRun CommRingOps LawfulCommRing

set_option autoImplicit false

section Hidden

variable {R P : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- Run `i` of the proof `cs` is the hiding run of a verifier whose transparent run accepts every
strategy on at most `X · |S|^(n_i - 1)` of its `n_i` coins (the claims judged by `Q`, the committed
table). -/
def SoundRun (S : List R) (Q : P → R → Bool) (cs : List (Co R P)) (X : Nat) (i : Nat) : Prop :=
  ∃ hi : i < cs.length, ∀ msg : Nat → List R → R,
    ((tuples S (cs[i]).n).filter (clearAccepts Q (cs[i]).prog msg)).length * S.length
      ≤ X * S.length ^ (cs[i]).n

/-- A link is checked by the proof: when it does not hold, some run of the proof is sound. -/
def Checked (S : List R) (Q : P → R → Bool) (cs : List (Co R P)) (X : Nat) (ok : Prop) : Prop :=
  ¬ ok → ∃ i, SoundRun S Q cs X i

/-- **Every link of the trace is checked by a run of the proof.** -/
structure LinkRuns (S : List R) (Q : P → R → Bool) (cs : List (Co R P)) (X : Nat) (b : SemBook)
    (T : Trace) : Prop where
  exec : ∀ W, Checked S Q cs X (execLink T W).Ok
  arena : Checked S Q cs X (arenaLink T).Ok
  hash : Checked S Q cs X (hashLink T).Ok
  adj : ∀ t ∈ T.tabs, Checked S Q cs X (adjLink t).Ok
  static : ∀ t ∈ T.tabs, ∀ key, Checked S Q cs X (staticLink b T.tabs t key).Ok
  table : ∀ t ∈ T.tabs, ∀ tp, Effect.tread tp ∈ (compile t.1).effects → Checked S Q cs X (tableLink t tp).Ok
  aligned : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → Checked S Q cs X (AlignedOk T t p)

/-- **Every link holds, or some run of the proof is sound.** -/
theorem LinkRuns.ok_or_sound {S : List R} {Q : P → R → Bool} {cs : List (Co R P)} {X : Nat} {b : SemBook}
    {T : Trace} (h : LinkRuns S Q cs X b T) : T.LinksOk b ∨ ∃ i, SoundRun S Q cs X i := by
  refine (Classical.em (T.LinksOk b)).imp_right fun hn => ?_
  by_cases h1 : ∀ W, (execLink T W).Ok
  case neg =>
    obtain ⟨W, hW⟩ := Classical.not_forall.mp h1
    exact h.exec W hW
  by_cases h2 : (arenaLink T).Ok
  case neg => exact h.arena h2
  by_cases h3 : (hashLink T).Ok
  case neg => exact h.hash h3
  by_cases h4 : ∀ t ∈ T.tabs, (adjLink t).Ok
  case neg =>
    obtain ⟨t, ht⟩ := Classical.not_forall.mp h4
    obtain ⟨ht, hbad⟩ := Classical.not_imp.mp ht
    exact h.adj t ht hbad
  by_cases h5 : ∀ t ∈ T.tabs, ∀ key, (staticLink b T.tabs t key).Ok
  case neg =>
    obtain ⟨t, ht⟩ := Classical.not_forall.mp h5
    obtain ⟨ht, hk⟩ := Classical.not_imp.mp ht
    obtain ⟨key, hbad⟩ := Classical.not_forall.mp hk
    exact h.static t ht key hbad
  by_cases h6 : ∀ t ∈ T.tabs, ∀ tp, Effect.tread tp ∈ (compile t.1).effects → (tableLink t tp).Ok
  case neg =>
    obtain ⟨t, ht⟩ := Classical.not_forall.mp h6
    obtain ⟨ht, hk⟩ := Classical.not_imp.mp ht
    obtain ⟨tp, htp⟩ := Classical.not_forall.mp hk
    obtain ⟨htp, hbad⟩ := Classical.not_imp.mp htp
    exact h.table t ht tp htp hbad
  by_cases h7 : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → AlignedOk T t p
  case neg =>
    obtain ⟨t, ht⟩ := Classical.not_forall.mp h7
    obtain ⟨ht, hk⟩ := Classical.not_imp.mp ht
    obtain ⟨p, hp⟩ := Classical.not_forall.mp hk
    obtain ⟨hp, hk⟩ := Classical.not_imp.mp hp
    obtain ⟨hperm, hbad⟩ := Classical.not_imp.mp hk
    exact h.aligned t ht p hp hperm hbad
  exact absurd ⟨h1, h2, h3, h4, h5, h6, h7⟩ hn

/-- **A hiding `sem_vm` proof: the trace is in the book's semantics, or its runs pass on few coins.**

For every book and every committed trace whose lanes satisfy their regions' circuits (`hSat`, as in
`trace_sound`), and every list of hiding runs `cs` that checks each link of the trace
(`LinkRuns`): EITHER every enabled lane's record is in `BookSem b (heapOf T.arena) T.spongeRel`,
and so is the entry's when its `en` word is `!0` and the wiring copies it to lane 0 of the entry
region; OR, for every mask bank fixed before the coins and every prover `A` (each run's strategy a
function of the coins before it), the hiding verifier accepts every run on at most
`(X + 1) · |S|^(N - 1)` of the `|S|^N` tuples of the `N` coins of all the runs. -/
theorem hidden_trace_sound (S : List R) (hS : S.Nodup) (b : SemBook)
    (hcost : ∀ src ∈ b.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (Q : P → R → Bool) (cs : List (Co R P)) (X : Nat) (hruns : LinkRuns S Q cs X b T)
    (bank : Nat → R) (A : List R → Adv R) :
    ((∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
        BookSem b (heapOf T.arena) T.spongeRel (recOfVals ((compile l.1).record.map l.2))) ∧
      (T.entry entryWEn = BitVec.allOnes 64 → T.RootCopy entryRecord →
        BookSem b (heapOf T.arena) T.spongeRel (recOfVals (entryRecord.map T.entry)))) ∨
    ((tuples S (Co.total cs)).filter (chainAccepts Q bank A cs [])).length * S.length
      ≤ (X + 1) * S.length ^ Co.total cs := by
  rcases hruns.ok_or_sound with hOk | ⟨i, hi, hX⟩
  · exact Or.inl ⟨links_book_sound b hcost T hSat hOk, links_entry_sound b hcost T hSat hOk⟩
  · exact Or.inr (chain_hidden_sound S hS Q bank A X cs i hi hX [])

end Hidden

#assert_std_axioms LinkRuns.ok_or_sound hidden_trace_sound

end PanZk.Zkvm.SemVmLinks
