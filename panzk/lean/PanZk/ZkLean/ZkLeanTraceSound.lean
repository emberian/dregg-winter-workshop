import PanZk.ZkLean.ZkLeanLinksWF
import PanZk.ZkLean.ZkLeanWholeBook

/-!
# `PanZk.ZkLean.ZkLeanTraceSound`: from a committed trace of the CIC book to a typing

`SemVmLinks.trace_sound_real` gives the runs of a committed trace over the Keccak-p relation; the
whole-book theorem speaks of a sponge *function*. Every hash of the book takes eight words and
returns four (`wordOp`), and there the relation is the graph of one function, `realSponge`
(`bookSem_realSponge`). `zkLeanSemBook_trace_typed` composes the two: a committed trace whose entry is
an accepted root of a certificate without ports proves its goal, or a hash event occurred, or some
link check passed on few of its coins.
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.ExecLookup
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmLinks
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook
open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.PointerLink

set_option autoImplicit false
set_option maxRecDepth 8192

/-! ## A hash query of a region of word operations has eight words in and four out -/

/-- An operation on words, cells, one-block hashes and pointer calls: the ones the CIC book is made of. -/
def wordOp : SOp → Bool
  | .hash _ ins => ins.length == 8
  | .callRow0 .. | .look .. | .peek .. | .tread .. => false
  | .extLin .. | .extMul .. | .extFromWords .. | .extToWords .. => false
  | .hashAl .. | .block .. | .twistRd .. | .twistWr .. => false
  | _ => true

def HashShape (l : List (Query × Reply)) : Prop :=
  ∀ q ∈ l, ∀ ins nout, q.1 = .hash ins nout → ins.length = 8 ∧ nout = 4

theorem HashShape.snoc {l : List (Query × Reply)} (h : HashShape l) {q : Query × Reply}
    (hq : ∀ ins nout, q.1 = .hash ins nout → ins.length = 8 ∧ nout = 4) : HashShape (l ++ [q]) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · rw [List.mem_singleton] at hx; subst hx; exact hq

theorem hashShape_estep (es : ESt) (op : SOp) (hop : wordOp op = true) (h : HashShape es.log) :
    HashShape (estep es op).log := by
  cases op <;> try (simp [wordOp] at hop; done)
  case hash c ins =>
    have hl : ins.length = 8 := by simpa [wordOp] using hop
    simp only [estep, hashOp]
    split
    · refine h.snoc fun i n hq => ?_
      simp only [Query.hash.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact ⟨by rw [List.length_map, hl], rfl⟩
    · exact h
  case hashRead c p =>
    simp only [estep, hashReadOp]
    split
    · exact (h.snoc (q := (.read _, _)) (by intro _ _ hq; simp at hq)).snoc (by intro _ _ hq; simp at hq)
    · exact h
  all_goals
    simp only [estep, trapOp, readOp, allocOp, callOp]
    first
      | exact h
      | (split
         · first | exact h | exact h.snoc (by intro _ _ hq; simp at hq)
         · first | exact h | exact h.snoc (by intro _ _ hq; simp at hq))

theorem hashShape_evalSrc (src : SemSrc) (hops : src.ops.all wordOp = true) (a0 a1 f : BitVec 64) (cs : List (BitVec 64))
    (rs : List Reply) : HashShape (evalSrc src a0 a1 f cs rs).log := by
  have key : ∀ (ops : List SOp) (p : ESt × List Dsig.BinField.BinExt320), ops.all wordOp = true → HashShape p.1.log →
      HashShape (ops.foldl estepX p).1.log := by
    intro ops
    induction ops with
    | nil => intro p _ h; exact h
    | cons op ops ih =>
      intro p ho h
      rw [List.all_cons, Bool.and_eq_true] at ho
      refine ih _ ho.2 ?_
      have hs := hashShape_estep p.1 op ho.1 h
      cases op <;> first | exact hs | (have := ho.1; simp [wordOp] at this; done)
  exact key src.ops _ hops (by intro q hq; exact absurd hq (by simp [einit]))

/-! ## The sponge function -/

/-- `Keccak-p[1600, rounds]` as a one-block sponge from eight words to four. -/
def realSponge (rounds : Nat) (dom : UInt8) : Sponge64 := fun x =>
  let o := spongeOutOf rounds dom [x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2]
  (o.getD 0 0#64, o.getD 1 0#64, o.getD 2 0#64, o.getD 3 0#64)

theorem semSponge_real {rounds : Nat} {dom : UInt8} {heap : Heap} {ins r : List (BitVec 64)} (hin : ins.length = 8)
    (h : ReplyOk heap (fun io => SpongeReal rounds dom io ∨ PermReal rounds io) (.hash ins 4, r)) :
    SemSponge (realSponge rounds dom) (ins ++ r) := by
  obtain ⟨_, hr⟩ := replyOk_hash_real hin h
  have hl : r.length = 4 := h.1
  match ins, hin with
  | [i0, i1, i2, i3, i4, i5, i6, i7], _ =>
    match r, hl with
    | [o0, o1, o2, o3], _ =>
      show (o0, o1, o2, o3) = realSponge rounds dom (i0, i1, i2, i3, i4, i5, i6, i7)
      unfold realSponge
      dsimp only
      rw [← hr]; rfl

/-- **Over a book of word operations the Keccak-p relation is the graph of `realSponge`.** -/
theorem bookSem_realSponge {bk : SemBook} (hbk : bk.srcs.all (fun s => s.ops.all wordOp) = true) {heap : Heap} {rounds : Nat}
    {dom : UInt8} {rec : SRec} (h : BookSem bk heap (fun io => SpongeReal rounds dom io ∨ PermReal rounds io) rec) :
    BookSem bk heap (SemSponge (realSponge rounds dom)) rec := by
  induction h with
  | mk r calls hruns _ ih =>
    refine Derives.mk r calls ?_ ih
    obtain ⟨src, hsrc, hreg, hcl, rs, hret, hfo, hst, hcalls, hrep⟩ := hruns
    refine ⟨src, hsrc, hreg, hcl, rs, hret, hfo, hst, hcalls, fun q hq => ?_⟩
    have hshape := hashShape_evalSrc src (List.all_eq_true.mp hbk src hsrc) r.arg0 r.arg1 r.fuelIn r.carry rs q hq
    have hr := hrep q hq
    obtain ⟨q, rep⟩ := q
    cases q with
    | hash ins nout =>
      obtain ⟨h8, rfl⟩ := hshape ins nout rfl
      exact ⟨hr.1, semSponge_real h8 hr⟩
    | _ => exact hr

/-! ## The composition -/

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **A committed trace of the CIC book whose entry is an accepted root proves its goal.** The entry
record `e` is the one the wiring copies to lane 0 of the entry region; the other hypotheses on the
trace are `trace_sound_real`'s, those on the statement `zkLeanSemBook_regions_sound`'s. -/
theorem zkLeanSemBook_trace_typed (S : List R) (hS : S.Nodup) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ zkLeanSemBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (rounds : Nat) (dom : UInt8)
    (hTab : ∀ j, j < 2 ^ T.spongeLg → ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ spongeRec T j = spongeRecOf rounds v)
    (hComp : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → ∀ i, i < t.2.length →
      ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ compRec T t.1 p i = spongeRecOf rounds v)
    (hPerm : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, isPerm p → ∀ w ∈ t.2, PermReal rounds (p.vals.map w))
    (hEn : T.entry entryWEn = BitVec.allOnes 64) (hCopy : T.RootCopy entryRecord)
    (e : SRec) (he : e = recOfVals (entryRecord.map T.entry)) (hregion : e.region = 0#64) (hok : e.status = 0#64)
    (env : Env) {d : Nat} (tree : MerkleTree (realSponge rounds dom) d) (entries : List EnvEntry) (count : BitVec 64)
    (stmt : List Block64)
    (hEnv : EnvStatement (realSponge rounds dom) (· ∈ stmt) env tree entries count (readHash4 (heapOf T.arena) e.arg0))
    (goalExpr : Expr) (hGoal : HashOf (realSponge rounds dom) (· ∈ stmt) goalExpr (readHash4 (heapOf T.arena) (e.arg0 + 4#64)))
    (hClosed : nPort (heapOf T.arena) (hdrBundle (heapOf T.arena) e.arg0) = 0#64) :
    (∃ pf : Expr, LowTyped ⟨env, []⟩ [] pf goalExpr) ∨
    (∃ traceBlocks : List Block64,
      (∀ x ∈ traceBlocks, TraceQueriedSponge zkLeanSemBook (heapOf T.arena) (realSponge rounds dom) x e) ∧
      HashEvent (realSponge rounds dom)
        (fun x => x ∈ traceBlocks ∨ x ∈ stmt)) ∨
    ∃ c ∈ T.checks (R := R) zkLeanSemBook, c.Small S := by
  rcases zkLeanSemBook_trace_sound S hS T hSat rounds dom hTab hComp hPerm with ⟨_, hentry⟩ | hsmall
  · have hsem := bookSem_realSponge (by kernel_decide) (hentry hEn hCopy)
    rw [← he] at hsem
    obtain ⟨blocks, hq, h⟩ := zkLeanSemBook_regions_sound _ _ e hsem hregion hok env tree entries count stmt hEnv
      goalExpr hGoal hClosed
    rcases h with h | h
    · exact Or.inr (Or.inl ⟨blocks, hq, h⟩)
    · exact Or.inl h.1
  · exact Or.inr (Or.inr hsmall)

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.bookSem_realSponge
  PanZk.ZkLean.SemVmBookSound.zkLeanSemBook_trace_typed
