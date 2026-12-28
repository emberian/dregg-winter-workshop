-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3AnswerCount
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanRegions

/-!
# Running the directory count in either custody book

The active fragment starts at the entry's call of `answerCountM`. Its log
contains real subruns of the same book, including the recursive openings
and the ordered record walk. The force-window comparison comes later.
-/
namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmState PanZk.Zkvm.SemBookWP
set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel} {mem : Heap}

/-- The two call sites in `answeredCustodyBook` and `answeredSpanBook`. -/
inductive AnswerEntry where
  | batch
  | span (fixed : Dg)

namespace AnswerEntry

def book : AnswerEntry → SemBook
  | .batch => answeredCustodyBook
  | .span fixed => answeredSpanBook fixed

def cell : AnswerEntry → Word
  | .batch => 19#64
  | .span _ => 21#64

def count (entry : AnswerEntry) : EntryCount :=
  match entry with
  | .batch => answerCountM 42 43 entry.cell
  | .span _ => answerCountM 19 20 entry.cell

/- For the count fragment, the closed step's regions retain their contracts.
Outside them we need only the two new lanes and the arities separating
calls to the other custody regions from those to the closed step. -/
private def batchAux (H : Comp) (Q : Asked) (P : Permutation) : BookContracts answeredCustodyBook := fun k =>
  if k = 42 then openedC H Q
  else if k = 43 then answeredC H Q directoryKey
  else if 0 < k ∧ k < rClose3 then closedContracts H Q P k
  else fun _ _ _ cs _ => cs.length = if k = 0 ∨ k = rClose3 then 8 else
    if k = rRecord then 16 else if k = rOut then 10 else 6

private theorem batchAux_lift {c : SRec} (h : ContractCallOk (batchAux H Q P) mem c)
    (n : (c.carry.length != 8 && c.carry.length != 16 && c.carry.length != 10 && c.carry.length != 6) = true) :
    ContractCallOk (closedContracts H Q P) mem c := by
  intro ok
  have a := h ok
  simp only [Bool.and_eq_true, bne_iff_ne] at n
  dsimp only [batchAux] at a
  split at a
  · exact absurd a.1 n.1.1.1
  split at a
  · exact absurd a.1 n.2
  split at a
  · exact a
  split at a
  · exact absurd a n.1.1.1
  split at a
  · exact absurd a n.1.1.2
  split at a
  · exact absurd a n.1.2
  · exact absurd a n.2

/-- Region numbers and carried widths are static even for the large
settlement entries. Read the two fields without unfolding the program. -/
private theorem by_arity {b : SemBook} {K : BookContracts b} {src : SemSrc}
    {k width : Nat} {name : String} {prog : SemM (W .u64)}
    (e : src = SemM.regionC k name 1 width prog) (lt : k < 2 ^ 64)
    (h : ∀ heap a b (cs : List Word) ret, cs.length = width → K k heap a b cs ret) :
    src.regionId < 2 ^ 64 ∧ RegionSatisfiesContract b sponge K src := by
  have rid : src.regionId = k := by rw [e, SemM.regionC, TransparentRun.regionC_regionId]
  have len : src.ncarry = width := by rw [e, SemM.regionC, TransparentRun.regionC_ncarry]
  refine ⟨rid.symm ▸ lt, ?_⟩
  intro heap a b fuel cs rs arity _ _
  rw [rid]
  exact h _ _ _ _ _ (arity.trans len)

private theorem batchAux_run (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    {c : SRec} (run : BookSem answeredCustodyBook mem sponge c) :
    ContractCallOk (batchAux H Q P) mem c := by
  have aux : ∀ src ∈ answeredCustodyBook.srcs, src.regionId < 2^64 ∧
      RegionSatisfiesContract answeredCustodyBook sponge (batchAux H Q P) src := by
    intro src m
    change src ∈ SemM.regionC 0 "ssq_settle_answered" 1 8 (settleProgWith (count .batch)) ::
      ((closedSrcs ++ [close3Src, recordSrc, outSrc, nodeSrc, leafSrc]) ++
        [openedSrcAt 42 1, answeredSrcAt 43 directoryKey]) at m
    rcases List.mem_cons.mp m with e | m
    · exact by_arity e (by decide) fun _ _ _ _ _ len => len
    rcases List.mem_append.mp m with m | m
    · rcases List.mem_append.mp m with m | m
      · have facts := List.all_eq_true.mp sv3_closed_calls src m
        simp only [Bool.and_eq_true, decide_eq_true_eq] at facts
        obtain ⟨low, calls⟩ := facts
        have lt : src.regionId < 37 := low.2
        refine ⟨by omega, ?_⟩
        intro heap a b fuel cs rs len ok log
        rw [batchAux, if_neg (by omega), if_neg (by omega), if_pos low]
        exact closedStepBook_regions hs hp src (List.mem_cons_of_mem closeSrc m) heap a b fuel cs rs len ok
          fun qr hit => ⟨(log qr hit).1, fun r e =>
            batchAux_lift ((log qr hit).2 r e) (evalSrc_calls src calls a b fuel cs rs qr hit r e)⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with e | e | e | e | e <;>
          exact by_arity e (by decide) fun _ _ _ _ _ len => len
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with e | e
      · rw [e]
        refine ⟨?_, opened_region _ (by decide) (by decide) rfl rfl hs⟩
        rw [openedSrcAt, SemM.regionC, TransparentRun.regionC_regionId]
        decide
      · rw [e]
        refine ⟨?_, answered_region _ (by decide) directoryKey rfl hs⟩
        rw [answeredSrcAt, SemM.regionC, TransparentRun.regionC_regionId]
        decide
  exact prove_sembook_all_records _ (fun s m => (aux s m).1) _ _ (fun s m => (aux s m).2) _ _ run

private def spanAux (fixed : Dg) (H : Comp) (Q : Asked) : BookContracts (answeredSpanBook fixed) := fun k =>
  if k = 19 then openedC H Q
  else if k = 20 then answeredC H Q directoryKey
  else spanContracts fixed H Q k

private theorem spanAux_lift {fixed : Dg} {c : SRec} (h : ContractCallOk (spanAux fixed H Q) mem c) :
    ContractCallOk (spanContracts fixed H Q) mem c := by
  intro ok
  have a := h ok
  dsimp only [spanAux] at a
  split at a
  · rename_i e
    rw [e]
    exact True.intro
  split at a
  · rename_i e
    rw [e]
    exact True.intro
  exact a

private theorem spanAux_run (hs : IsComp H Q sponge) (hk : MlDsaBook.IsPerm sponge)
    {fixed : Dg} {c : SRec} (run : BookSem (answeredSpanBook fixed) mem sponge c) :
    ContractCallOk (spanAux fixed H Q) mem c := by
  have aux : ∀ src ∈ (answeredSpanBook fixed).srcs, src.regionId < 2^64 ∧
      RegionSatisfiesContract (answeredSpanBook fixed) sponge (spanAux fixed H Q) src := by
    intro src m
    change src ∈ (custodySpanBook fixed).srcs.set rSpanSettle
      (SemM.regionC rSpanSettle "ssq_span_settle_answered" 1 8
        (spanSettleProgWith (count (.span fixed)) fixed)) ++
      [openedSrcAt 19 rSpanClimb, answeredSrcAt 20 directoryKey] at m
    rcases List.mem_append.mp m with m | m
    · rcases List.mem_or_eq_of_mem_set m with m | e
      · have lt := List.mem_map_of_mem (f := (·.regionId)) m
        rw [custodySpanBook_ids fixed, List.mem_range] at lt
        refine ⟨by omega, ?_⟩
        intro heap a b fuel cs rs len ok log
        rw [spanAux, if_neg (by omega), if_neg (by omega)]
        exact custodySpanBook_helper_regions fixed hs hk src m heap a b fuel cs rs len ok
          fun qr hit => ⟨(log qr hit).1, fun r e => spanAux_lift ((log qr hit).2 r e)⟩
      · exact by_arity e (by decide) fun _ _ _ _ _ _ => True.intro
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with e | e
      · rw [e]
        refine ⟨?_, opened_region _ (by decide) (by decide) rfl rfl hs⟩
        rw [openedSrcAt, SemM.regionC, TransparentRun.regionC_regionId]
        decide
      · rw [e]
        refine ⟨?_, answered_region _ (by decide) directoryKey rfl hs⟩
        rw [answeredSrcAt, SemM.regionC, TransparentRun.regionC_regionId]
        decide
  exact prove_sembook_all_records _ (fun s m => (aux s m).1) _ _ (fun s m => (aux s m).2) _ _ run

variable {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
variable {names nrec rtape zero acts : W .u64} {pre post : DW}

private theorem count_bwp (entry : AnswerEntry) (hs : IsComp H Q sponge)
    (hp : IsPerm P sponge) (hk : MlDsaBook.IsPerm sponge)
    (h0 : V zero.id = 0#64) (hw : names.id < n ∧ nrec.id < n ∧ rtape.id < n ∧ zero.id < n)
    (hd : pre.Lt n ∧ post.Lt n) (ha : acts.id < n) :
    SemBWP mem sponge (BookSem entry.book mem sponge) V g true n es
      (entry.count names nrec rtape zero pre post acts)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ CountedAnswers H Q (pre.v V) (post.v V)
        (recordsAt mem (V nrec.id).toNat (V rtape.id)) (V acts.id) (V o.id) (V nrec.id) ∧
        let ptrs := mem (V names.id + entry.cell)
        let d := directoryViewAt mem ptrs.1
        let e := directoryViewAt mem ptrs.2
        DirectoryAt H Q directoryKey (pre.v V) d ∧ DirectoryAt H Q directoryKey (post.v V) e ∧
        EndpointAt mem ptrs.1 d ∧ EndpointAt mem ptrs.2 e) := by
  cases entry with
  | batch =>
    refine answerCountM_endpoints (rO := 42) (rA := 43) hs (by decide) (by decide) ?_ ?_ h0 hw hd ha
    all_goals
      intro c run ok eq
      have contract := batchAux_run hs hp run ok
      rw [eq] at contract
      exact contract
  | span fixed =>
    refine answerCountM_endpoints (rO := 19) (rA := 20) hs (by decide) (by decide) ?_ ?_ h0 hw hd ha
    all_goals
      intro c run ok eq
      have contract := spanAux_run (fixed := fixed) hs hk run ok
      rw [eq] at contract
      exact contract

/-- Read old wires from the input state and the returned wire from the
evaluator. No valuation, lane contract or opening is supplied by the caller. -/
theorem after_eval (entry : AnswerEntry) (hs : IsComp H Q sponge)
    (hp : IsPerm P sponge) (hk : MlDsaBook.IsPerm sponge)
    (len : es.vals.length = n) (hg : g.id < n) (on_ : (es.v g.id).getLsbD 0 = true)
    (h0 : es.v zero.id = 0#64) (hw : names.id < n ∧ nrec.id < n ∧ rtape.id < n ∧ zero.id < n)
    (hd : pre.Lt n ∧ post.Lt n) (ha : acts.id < n) :
    let r := runSem (entry.count names nrec rtape zero pre post acts) g n
    let out := evalSOps r.2.2 es
    out.status = 0#64 → (∀ qr ∈ out.log, EnvLogOk mem sponge (BookSem entry.book mem sponge) qr) →
    let rs := recordsAt mem (es.v nrec.id).toNat (es.v rtape.id)
    CountedAnswers H Q (pre.v es.v) (post.v es.v) rs (es.v acts.id) (out.v r.1.id) (es.v nrec.id) ∧
    DirectoryAnswers H Q directoryKey (pre.v es.v) (post.v es.v) rs ∧
    let ptrs := mem (es.v names.id + entry.cell)
    let d := directoryViewAt mem ptrs.1
    let e := directoryViewAt mem ptrs.2
    DirectoryAt H Q directoryKey (pre.v es.v) d ∧ DirectoryAt H Q directoryKey (post.v es.v) e ∧
    EndpointAt mem ptrs.1 d ∧ EndpointAt mem ptrs.2 e := by
  intro r out ok log rs
  have keep : Agree out.v es := Agree.of_extends (evalSOps_extends r.2.2 es fun op m =>
    ((entry.count names nrec rtape zero pre post acts g).wf n 0 []).2.2.2.2.2.1 op (List.mem_reverse.mp m))
      (fun _ _ => rfl)
  rw [Agree, len] at keep
  have same : ∀ {d : DW}, d.Lt n → d.v out.v = d.v es.v :=
    fun {_} h => Dg.ext (keep _ h.a) (keep _ h.b) (keep _ h.c) (keep _ h.d)
  have result := ((entry.count_bwp (V := out.v) (g := g) (es := es) (mem := mem) hs hp hk
    ((keep _ hw.2.2.2).trans h0) hw hd ha).hold len hg (by rw [keep _ hg]; exact on_)
      (fun _ _ => rfl) ok log).2.2
  rw [same hd.1, same hd.2, keep _ hw.1, keep _ hw.2.1, keep _ hw.2.2.1, keep _ ha] at result
  exact ⟨result.1, result.1.1, result.2⟩

/-- Compare the actual remaining word with the entries-only budget. A
closed batch owes only its records. A span adds precisely the calls that
did not go back on its exit tape. The span guard and the walk's length
give the no-wrap bound needed by `CountedAnswers.ledger`. -/
def forceBudget (entry : AnswerEntry) (H : Comp) (mem : Heap) (rs : List Record)
    (nr rest acts : Word) (delta : Nat) : Prop :=
  match entry with
  | .batch => rest = nr → acts.toNat = rs.length + delta
  | .span _ => ∀ (ref i : Word) (ds : List Crossing), SpanTaken H ref i rs ds →
      nr.toNat < 2 ^ 32 → rest = nr + w64 (spanCalls (spanTapeExits mem) i ds) →
      acts.toNat = owes (spanTapeExits mem) i ds + delta

private theorem force_of_count (entry : AnswerEntry) {rs : List Record} {nr rest total : Word} {delta : Nat}
    (length : rs.length = nr.toNat)
    (compare : ∀ calls : Word, nr.toNat + calls.toNat < 2 ^ 64 → rest = nr + calls →
      total.toNat = nr.toNat + calls.toNat + delta) :
    forceBudget entry H mem rs nr rest total delta := by
  cases entry with
  | batch =>
    intro eq
    simpa [length] using compare 0#64 (by simpa using nr.isLt) (by simpa using eq)
  | span fixed =>
    intro ref i ds walk small eq
    have len := walk.length.symm.trans length
    have le := spanCalls_le (spanTapeExits mem) i ds
    have fits : spanCalls (spanTapeExits mem) i ds < 2 ^ 64 := by omega
    have exactCalls : (w64 (spanCalls (spanTapeExits mem) i ds)).toNat = spanCalls (spanTapeExits mem) i ds := by
      rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    rw [owes_eq_len_add_spanCalls, len, ← exactCalls]
    exact compare _ (by omega) eq

open PanZk.Zkvm.ObliviousDirectoryAccount (DirState)

/-- Reopen an arbitrary ordered prefix of the vault's records at the
directory's current answer digest. -/
private theorem prior_answers {a : Dg} (taken : List Record)
    (asked : ChainIn H Q Dg.zero (answersOf (addressed directoryKey taken)))
    (digest : a = chain H (answersOf (addressed directoryKey taken))) :
    Answering H Q directoryKey taken (addressed directoryKey taken) a := by
  rw [digest]
  exact .batch .start taken (addressed directoryKey taken) (fun _ h => (mem_addressed.mp h).2)
    asked asked rfl

/-- The entry supplies its three header reads. Both views are decoded
from the checked cells, so the caller can compare independent child
openings with them. Accounting holds before the later force comparison.
An ordered prefix lets us extend the history or rule out omissions. -/
theorem ledger (entry : AnswerEntry) (hs : IsComp H Q sponge)
    (hp : IsPerm P sponge) (hk : MlDsaBook.IsPerm sponge)
    (len : es.vals.length = n) (hg : g.id < n) (on_ : (es.v g.id).getLsbD 0 = true)
    (h0 : es.v zero.id = 0#64) (hw : names.id < n ∧ nrec.id < n ∧ rtape.id < n ∧ zero.id < n)
    (hd : pre.Lt n ∧ post.Lt n) (ha : acts.id < n)
    (base : es.v names.id = (mem 9#64).2)
    (number : es.v nrec.id = (mem ((mem 9#64).2 + 10#64)).1)
    (tape : es.v rtape.id = (mem ((mem 9#64).2 + 11#64)).2)
    {s t : L2State} (nb : ¬ Broken H Q)
    (w : StateIn H Q s) (root : RootIn H Q s) (w' : StateIn H Q t) (root' : RootIn H Q t)
    (left : pre.v es.v = rootOf H s) (right : post.v es.v = rootOf H t) :
    let r := runSem (entry.count names nrec rtape zero pre post acts) g n
    let out := evalSOps r.2.2 es
    out.status = 0#64 → (∀ qr ∈ out.log, EnvLogOk mem sponge (BookSem entry.book mem sponge) qr) →
    let p := (mem 9#64).2
    let nr := (mem (p + 10#64)).1
    let rs := recordsAt mem nr.toNat (mem (p + 11#64)).2
    let a := directoryViewAt mem (mem (p + entry.cell)).1
    let b := directoryViewAt mem (mem (p + entry.cell)).2
    DirectoryAt H Q directoryKey (rootOf H s) a ∧ DirectoryAt H Q directoryKey (rootOf H t) b ∧
    (∀ x, DirectoryAt H Q directoryKey (rootOf H s) x → x = a) ∧
    (∀ y, DirectoryAt H Q directoryKey (rootOf H t) y → y = b) ∧
    (rootOf H s = rootOf H t → a = b) ∧
    NativePort a ∧ NativePort b ∧ a.mode.a = b.mode.a ∧ a.port.b = b.port.b ∧
    a.answers.toNat ≤ b.answers.toNat ∧ b.answers.toNat - a.answers.toNat ≤ rs.length ∧
    (es.v acts.id).toNat = (out.v r.1.id).toNat + (b.answers.toNat - a.answers.toNat) ∧
    forceBudget entry H mem rs nr (out.v r.1.id) (es.v acts.id) (b.answers.toNat - a.answers.toNat) ∧
    ∀ (taken : List Record), ChainIn H Q Dg.zero (answersOf (addressed directoryKey taken)) →
      a.answered = chain H (answersOf (addressed directoryKey taken)) →
      (∀ as : List Record, (∀ rec ∈ as, rec.recipient = directoryKey) →
        ChainIn H Q a.answered (answersOf as) → b.answered = chainFrom H a.answered (answersOf as) →
        Answering H Q directoryKey (taken ++ rs) (addressed directoryKey taken ++ as) b.answered) ∧
      (b.answered = a.answered → ∀ rec ∈ rs, rec.recipient ≠ directoryKey) ∧
      ∀ (terms : DirectoryAnswer.Terms) (state : DirState) (rec : Record) (x : DirectoryAnswer.Request),
        rec.recipient = directoryKey → ChainIn H Q a.answered rec.answerBlocks →
        b.answered = (DirectoryAnswer.answer H terms state a.answered rec x).answered →
        addressed directoryKey rs = [rec] := by
  intro r out ok log p nr rs a b
  have result := entry.after_eval hs hp hk len hg on_ h0 hw hd ha ok log
  rw [base, number, tape, left, right] at result
  have counted := result.1
  have ordered := result.2.1
  have before : DirectoryAt H Q directoryKey (rootOf H s) a := result.2.2.1
  have after : DirectoryAt H Q directoryKey (rootOf H t) b := result.2.2.2.1
  have s0 := WholeAt.of_state w root
  have s1 := WholeAt.of_state w' root'
  have budget := fun (calls : Word) => counted.ledger (calls := calls) nb w root w' root' before after
  have same : rootOf H s = rootOf H t → a = b := fun eq =>
    DirectoryAt.unique nb s0 before (eq.symm ▸ after)
  obtain ⟨_, u, v, hu, hv, nu, nv, mode, bal, up, few, room, rest⟩ := counted
  rw [DirectoryAt.unique nb s0 hu before] at nu mode bal up few room rest
  rw [DirectoryAt.unique nb s1 hv after] at nv mode bal up few room rest
  rw [BitVec.toNat_sub_of_le (show a.answers ≤ b.answers from up)] at few
  refine ⟨before, after, fun _ h => DirectoryAt.unique nb s0 h before,
    fun _ h => DirectoryAt.unique nb s1 h after, same, nu, nv, mode, bal, up, ?_, ?_, force_of_count entry (recordsAt_length ..) ?_, ?_⟩
  · rw [show rs.length = nr.toNat from recordsAt_length ..]
    exact few
  · change out.v r.1.id = es.v acts.id - (b.answers - a.answers) at rest
    rw [rest, BitVec.toNat_sub_of_le (show b.answers - a.answers ≤ es.v acts.id from room),
      ← BitVec.toNat_sub_of_le (show a.answers ≤ b.answers from up), Nat.sub_add_cancel room]
  · intro calls small check
    exact (budget calls small check).2
  · intro taken asked digest
    have prior := prior_answers taken asked digest
    exact ⟨fun as own chainIn next => ordered.extend nb s0 s1 before after prior own chainIn next,
      fun unchanged rec hit to => ordered.no_omission nb s0 s1 before after prior unchanged hit to,
      fun terms state rec x own asked next =>
        DirectoryAnswer.one_answer (t := terms) (s := state) (x := x) nb ordered s0 s1 before after prior own asked next⟩

#assert_std_axioms after_eval ledger

end AnswerEntry
end PanZk.Zkvm.SolanaSquared.Book
