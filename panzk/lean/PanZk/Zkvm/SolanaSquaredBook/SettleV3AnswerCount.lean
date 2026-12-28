-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3AnswerBook
import PanZk.Zkvm.SolanaSquaredBook.DirectoryAnswer

/-!
# The action budget of the two answered entries

The words subtracted from the action count come from the metadata under
the two roots. Neither count may wrap. Both balances are checked against
the very ports in those authenticated openings.
-/
namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmState PanZk.Zkvm.SemBookWP
set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel} {mem : Heap}
variable {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

def NativePort (d : DirectoryView) : Prop :=
  d.port.a.toNat < 2 ∧ d.port.c = 0#64 ∧ d.port.d = 0#64

theorem answerEndpointM_bwp {p zero : W .u64} {d : DirectoryView}
    (opening : EndpointAt mem (V p.id) d) (h0 : V zero.id = 0#64) (hp : p.id < n) (hz : zero.id < n) :
    SemBWP mem sponge CallOk V g true n es (answerEndpointM p zero) (fun o n' _ =>
      n ≤ n' ∧ o.1.id < n' ∧ o.2.1.id < n' ∧ o.2.2.id < n' ∧
      V o.1.id = d.mode.a ∧ V o.2.1.id = d.port.b ∧ V o.2.2.id = d.answers ∧ NativePort d) := by
  obtain ⟨mode, port, count⟩ := opening
  unfold answerEndpointM
  bstep i hi
  sv3a_read tag unused ht
  bstep j hj
  refine SemBWP.step (sv3a_readPair (by wlt)) ?_
  intro pt _ _ _ ⟨_, ⟨_, _, _, _⟩, val⟩
  have ptv := val rfl
  bstep two htwo
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, small⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, c⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, d0⟩
  bstep k hk
  sv3a_read spare total hn
  have read : d.port = pt.v V := port.trans (by rw [← hj]; exact ptv.symm)
  have small := small rfl
  rw [htwo] at small
  refine .pure fun _ _ _ => ⟨by omega, by wlt, by wlt, by wlt, ?_, ?_, ?_, ?_⟩
  · rw [mode, ← hi]; exact ht.1
  · rw [read]; rfl
  · rw [count, ← hk]; exact hn.2
  · unfold NativePort
    rw [read]
    exact ⟨small, (c rfl).trans h0, (d0 rfl).trans h0⟩

/-- The exact postcondition needed by the entries-only branch, for either
header offset and any book providing the two lane contracts. -/
def CountedAnswers (H : Comp) (Q : Asked) (pre post : Dg) (rs : List Record) (acts remaining nrec : Word) : Prop :=
  DirectoryAnswers H Q directoryKey pre post rs ∧
  ∃ d e : DirectoryView, DirectoryAt H Q directoryKey pre d ∧ DirectoryAt H Q directoryKey post e ∧
    NativePort d ∧ NativePort e ∧ d.mode.a = e.mode.a ∧ d.port.b = e.port.b ∧
    d.answers.toNat ≤ e.answers.toNat ∧ (e.answers - d.answers).toNat ≤ nrec.toNat ∧
    (e.answers - d.answers).toNat ≤ acts.toNat ∧ remaining = acts - (e.answers - d.answers)

set_option maxHeartbeats 2000000 in
theorem answerCountM_endpoints (hs : IsComp H Q sponge) {rO rA : Nat} (hO : rO < 2 ^ 64) (hA : rA < 2 ^ 64) {cell : Word}
    (lane : ∀ c, CallOk c → c.status = 0#64 → c.region.toNat = rO → openedC H Q mem c.arg0 c.arg1 c.carry c.ret)
    (fold : ∀ c, CallOk c → c.status = 0#64 → c.region.toNat = rA → answeredC H Q directoryKey mem c.arg0 c.arg1 c.carry c.ret)
    {names nrec rtape zero acts : W .u64} {pre post : DW} (h0 : V zero.id = 0#64)
    (hw : names.id < n ∧ nrec.id < n ∧ rtape.id < n ∧ zero.id < n)
    (hd : pre.Lt n ∧ post.Lt n) (ha : acts.id < n) :
    SemBWP mem sponge CallOk V g true n es (answerCountM rO rA cell names nrec rtape zero pre post acts)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ CountedAnswers H Q (pre.v V) (post.v V)
        (recordsAt mem (V nrec.id).toNat (V rtape.id)) (V acts.id) (V o.id) (V nrec.id) ∧
        let ptrs := mem (V names.id + cell)
        let d := directoryViewAt mem ptrs.1
        let e := directoryViewAt mem ptrs.2
        DirectoryAt H Q directoryKey (pre.v V) d ∧ DirectoryAt H Q directoryKey (post.v V) e ∧
        EndpointAt mem ptrs.1 d ∧ EndpointAt mem ptrs.2 e) := by
  unfold answerCountM
  refine SemBWP.step (directoryM_cells hs hO hA lane fold h0 hw hd) ?_
  intro _ _ _ _ ⟨_, answered, before, after⟩
  let ptrs := mem (V names.id + cell)
  let d := directoryViewAt mem ptrs.1
  let e := directoryViewAt mem ptrs.2
  have dp : EndpointAt mem (mem (V names.id + cell)).1 d := ⟨rfl, rfl, rfl⟩
  have ep : EndpointAt mem (mem (V names.id + cell)).2 e := ⟨rfl, rfl, rfl⟩
  have endpoints := And.intro dp ep
  obtain ⟨_, _, _, _⟩ := hw
  bstep h hh
  sv3a_read p q hdr
  rw [← hh, ← hdr.1] at dp
  rw [← hh, ← hdr.2] at ep
  refine SemBWP.step (answerEndpointM_bwp dp h0 (by wlt) (by wlt)) ?_
  intro ⟨tag, bal, a⟩ _ _ _ ⟨_, t1, b1, a1, dt, db, da, nd⟩
  refine SemBWP.step (answerEndpointM_bwp ep h0 (by wlt) (by wlt)) ?_
  intro ⟨tag', bal', b⟩ _ _ _ ⟨_, t2, b2, a2, et, eb, ea, ne⟩
  dsimp only at t1 b1 a1 dt db da t2 b2 a2 et eb ea ⊢
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, tagEq⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, balanceEq⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, grows⟩
  bstep delta hdelta
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, few⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, room⟩
  refine (SemBWP.of_semWP (wp_subW (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, ho, _, result⟩
  refine ⟨by omega, ho, ⟨answered, d, e, before, after, nd, ne,
    dt.symm.trans ((tagEq rfl).trans et), db.symm.trans ((balanceEq rfl).trans eb), ?_⟩,
    before, after, endpoints⟩
  rw [← da, ← ea, ← hdelta]
  exact ⟨grows rfl, few rfl, room rfl, result⟩

theorem answerCountM_bwp (hs : IsComp H Q sponge) {rO rA : Nat} (hO : rO < 2 ^ 64) (hA : rA < 2 ^ 64) {cell : Word}
    (lane : ∀ c, CallOk c → c.status = 0#64 → c.region.toNat = rO → openedC H Q mem c.arg0 c.arg1 c.carry c.ret)
    (fold : ∀ c, CallOk c → c.status = 0#64 → c.region.toNat = rA → answeredC H Q directoryKey mem c.arg0 c.arg1 c.carry c.ret)
    {names nrec rtape zero acts : W .u64} {pre post : DW} (h0 : V zero.id = 0#64)
    (hw : names.id < n ∧ nrec.id < n ∧ rtape.id < n ∧ zero.id < n)
    (hd : pre.Lt n ∧ post.Lt n) (ha : acts.id < n) :
    SemBWP mem sponge CallOk V g true n es (answerCountM rO rA cell names nrec rtape zero pre post acts)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ CountedAnswers H Q (pre.v V) (post.v V)
        (recordsAt mem (V nrec.id).toNat (V rtape.id)) (V acts.id) (V o.id) (V nrec.id)) := by
  refine (answerCountM_endpoints hs hO hA lane fold h0 hw hd ha).weaken ?_
  exact fun _ _ _ _ ⟨le, lt, counted, _⟩ => ⟨le, lt, counted⟩

theorem CountedAnswers.entries_only {pre post : Dg} {rs : List Record} {acts rest nrec calls : Word}
    (h : CountedAnswers H Q pre post rs acts rest nrec)
    (small : nrec.toNat + calls.toNat < 2 ^ 64) (check : rest = nrec + calls) :
    ∃ d e : DirectoryView, DirectoryAt H Q directoryKey pre d ∧ DirectoryAt H Q directoryKey post e ∧
      d.port.b = e.port.b ∧ acts.toNat = nrec.toNat + calls.toNat + (e.answers.toNat - d.answers.toNat) := by
  obtain ⟨_, d, e, before, after, _, _, _, same, up, _, room, eq⟩ := h
  exact ⟨d, e, before, after, same, entries_and_answers up room small (eq.symm.trans check)⟩

/-- Use exactly the endpoints opened by an independent child under the
two ledger commitments. The force-window calculation leaves no actions
in excess of the two counts. -/
theorem CountedAnswers.ledger {s t : L2State} {rs : List Record} {acts rest nrec calls : Word}
    {a b : DirectoryView} (nb : ¬ Broken H Q)
    (w : StateIn H Q s) (root : RootIn H Q s) (w' : StateIn H Q t) (root' : RootIn H Q t)
    (h : CountedAnswers H Q (rootOf H s) (rootOf H t) rs acts rest nrec)
    (pre : DirectoryAt H Q directoryKey (rootOf H s) a) (post : DirectoryAt H Q directoryKey (rootOf H t) b)
    (small : nrec.toNat + calls.toNat < 2 ^ 64) (check : rest = nrec + calls) :
    a.port.b = b.port.b ∧ acts.toNat = nrec.toNat + calls.toNat + (b.answers.toNat - a.answers.toNat) := by
  obtain ⟨d, e, hd, he, eq⟩ := h.entries_only small check
  rw [DirectoryAt.unique nb (.of_state w root) pre hd, DirectoryAt.unique nb (.of_state w' root') post he]
  exact eq

#assert_std_axioms CountedAnswers.ledger answerEndpointM_bwp answerCountM_endpoints answerCountM_bwp CountedAnswers.entries_only
end PanZk.Zkvm.SolanaSquared.Book
