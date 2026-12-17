import PanZk.Zkvm.FixedPointSemVmVerifier
import PanZk.Zkvm.SemBookWP
import PanZk.ZkHol.Soundness

/-!
Root acceptance to exact counter endpoints or HOL derivability, modulo a
failed one-layer check or a collision in this log. See docs/notes/guest-induction.md.
-/
namespace PanZk.Zkvm.GuestInduction

open FixedPointSemVmVerifier SemBookWP SemVmRefine SemVmRegionsEmit SemReg
open SemDsl
set_option autoImplicit false

set_option maxHeartbeats 1600000

abbrev Word := BitVec 64
abbrev Boundary := Word × Word × Word × Word

def words (s : Boundary) : List Word := [s.1,s.2.1,s.2.2.1,s.2.2.2]

def observed (mem : Heap) : Boundary :=
  ((mem 0#64).1, (mem 0#64).2, mem 1#64)

def bump (s : Boundary) : Boundary := (s.1 + 1#64, s.2)

/-- Unfold the actual counter source. Even a prover choosing all replies must
    read both cells, pass the wrap trap and hash these eight words. -/
theorem counter_trace (mem : Heap) (sponge : SpongeRel)
    (a b fuel : Word) (rs : List Reply)
    (hf : ¬ fuel.toNat < 1)
    (hok : (evalSrc counterStepSrc a b fuel [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc counterStepSrc a b fuel [] rs).log,
      ReplyOk mem sponge qr) :
    (bump (observed mem)).1 ≠ 0#64 ∧
    sponge (words (observed mem) ++ words (bump (observed mem)) ++ rs.tail.tail.headD []) := by
  have ops : counterStepSrc.ops = [.const 1#64, .const 0#64, .consRead 2 3,
      .const 1#64, .add 3 6, .consRead 2 7, .const 1#64, .add 4 10, .isZero 11,
      .trap 12, .hashAl [4,5,8,9,11,5,8,9] 4, .hashAlloc 2 13 14 15 16] := rfl
  have cost : counterStepSrc.cost = 1 := rfl
  simp only [evalSrc, ops, List.foldl_cons, List.foldl_nil, estepX, estep, einit, cost,
    hf, ite_false, ESt.push, ESt.pushAll, ESt.v, ESt.runs, ESt.ask, ESt.reply,
    readOp, trapOp, hashAlOp, allocOp, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.nil_append, List.cons_append, Option.getD_some, Bool.true_and, decide_true, ite_true,
    show (1#64).getLsbD 0 = true by decide, maskOf_getLsbD_zero] at hok
  split at hok
  · simp at hok
  · rename_i h
    have use : ¬(rs.headD [])[0]?.getD 0#64 + 1#64 = 0#64 := by simpa using h
    simp only [evalSrc, ops, List.foldl_cons, List.foldl_nil, estepX, estep, einit, cost,
      hf, ite_false, ESt.push, ESt.pushAll, ESt.v, ESt.runs, ESt.ask, ESt.reply,
      readOp, trapOp, hashAlOp, allocOp, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.nil_append, List.cons_append, Option.getD_some, Bool.true_and, decide_true, ite_true,
      show (1#64).getLsbD 0 = true by decide, maskOf_getLsbD_zero, use, decide_false,
      Bool.false_eq_true, List.forall_mem_cons, ReplyOk] at hlog
    obtain ⟨h0,h1,⟨_,hhash⟩,_⟩ := hlog
    rw [h0] at use hhash
    rw [h1] at hhash
    exact ⟨use,hhash⟩

/-- Local execution with the aligned hash input pinned by the frontier.
    The opening-to-frontier binding is an extraction obligation. -/
def Leaf (x y : Boundary) : Prop :=
  ∃ (mem : Heap) (fuel : Word) (rs : List Reply) (digest : Boundary),
    ¬ fuel.toNat < 1 ∧
    (evalSrc counterStepSrc 0#64 0#64 fuel [] rs).status = 0#64 ∧
    ∀ qr ∈ (evalSrc counterStepSrc 0#64 0#64 fuel [] rs).log,
      ReplyOk mem (fun xs => xs = words x ++ words y ++ words digest) qr

def Advances (n : Nat) (x y : Boundary) : Prop :=
  y.1.toNat = x.1.toNat + n ∧ y.2 = x.2

theorem leaf_exact {x y : Boundary} (h : Leaf x y) : Advances 1 x y := by
  obtain ⟨mem,fuel,rs,digest,hf,hstatus,hlog⟩ := h
  obtain ⟨nz,pin⟩ := counter_trace mem _ _ _ _ _ hf hstatus hlog
  simp only [words, List.cons_append, List.nil_append, List.cons.injEq] at pin
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,_⟩ := pin
  have hx : observed mem = x := Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))
  have hy : bump (observed mem) = y := Prod.ext e4 (Prod.ext e5 (Prod.ext e6 e7))
  rw [hx] at hy nz
  subst y
  refine ⟨?_, rfl⟩
  change (x.1 + 1#64).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_one (by decide)]
  apply Nat.mod_eq_of_lt
  apply Classical.byContradiction
  intro bad
  have wrap : x.1.toNat + 1 = 2^64 := by
    have := x.1.isLt
    omega
  apply nz
  change x.1 + 1#64 = 0#64
  rw [BitVec.toNat_eq, BitVec.toNat_add, BitVec.toNat_one (by decide), wrap, Nat.mod_self,
    BitVec.toNat_zero]

open PanZk.OpenTheory PanZk.HolMeta PanZk.ZkHol
abbrev Sequent := List Term × Term

/-- Replace every use of an imported axiom by its derivation. This also
    covers uses under substitution, abstraction, weakening and deduction. -/
theorem discharge {base added : List Sequent} {hs : List Term} {c : Term}
    (available : ∀ a ∈ added, Deriv base a.1 a.2)
    (proof : Deriv (base ++ added) hs c) : Deriv base hs c := by
  induction proof with
  | ax hs c hm hc hh =>
    rcases List.mem_append.mp hm with h | h
    · exact .ax hs c h hc hh
    · exact available _ h
  | refl t α w => exact .refl t α w
  | assume t w => exact .assume t w
  | eqMp h₁ h₂ l r _ _ ih₁ ih₂ => exact .eqMp h₁ h₂ l r ih₁ ih₂
  | absThm hs l r α name ty _ hf ih => exact .absThm hs l r α name ty ih hf
  | appThm h₁ h₂ f g x y a b _ _ ih₁ ih₂ => exact .appThm h₁ h₂ f g x y a b ih₁ ih₂
  | deduct h₁ h₂ t u _ _ ih₁ ih₂ => exact .deduct h₁ h₂ t u ih₁ ih₂
  | beta bty body cod arg wb wa => exact .beta bty body cod arg wb wa
  | instTy hs c σ _ ih => exact .instTy hs c σ ih
  | instTm hs c θ _ ih => exact .instTm hs c θ ih
  | weaken hs hs' c _ h₁ h₂ ih => exact .weaken hs hs' c ih h₁ h₂

/-- Different tags distinguish a single counter invocation, a sequential
    wrapper (even at count one), and a reusable HOL sequent. -/
inductive Claim where
  | step (x y : Boundary)
  | seq (count : Nat) (x y : Boundary)
  | hol (s : Sequent)
  | holPair (left right : Sequent)

def Valid (base : List Sequent) : Claim → Prop
  | .step x y => Advances 1 x y
  | .seq n x y => 0 < n ∧ Advances n x y
  | .hol s => Deriv base s.1 s.2
  | .holPair l r => Deriv base l.1 l.2 ∧ Deriv base r.1 r.2

/-- One checked layer. The HOL witness uses arena-local row ids only
    inside the checker. Interfaces are decoded terms including hypotheses. -/
inductive Layer (base : List Sequent) : List Claim → Claim → Prop where
  | step {x y} : Leaf x y → Layer base [] (.step x y)
  | seed {x y} : Layer base [.step x y] (.seq 1 x y)
  | append {n x y z} :
      Layer base [.seq n x y, .step y z] (.seq (n+1) x z)
  | pair {l r : Sequent} :
      Layer base [.hol l, .hol r] (.holPair l r)
  | hol {d : Dag} {h c : Nat} {imports : List Sequent} :
      exports d h c = true → axsOf d = base ++ imports →
      Layer base (imports.map Claim.hol) (.hol (decL d.w.ar d.w.tb h, decTm d.w.ar d.w.tb c))

theorem Layer.sound {base : List Sequent} {xs : List Claim} {out : Claim}
    (checked : Layer base xs out) (parents : ∀ x ∈ xs, Valid base x) :
    Valid base out := by
  cases checked with
  | step h => exact leaf_exact h
  | seed => exact ⟨by decide, parents _ List.mem_cons_self⟩
  | @append n x y z =>
    obtain ⟨_,ab,tail⟩ := parents _ List.mem_cons_self
    obtain ⟨bc,tail'⟩ := parents _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨Nat.succ_pos _, by rw [bc,ab,Nat.add_assoc], tail'.trans tail⟩
  | pair => exact ⟨parents _ List.mem_cons_self,
      parents _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | @hol d h c imps ok ax =>
    have deriv := zkHolDag_exports_sound ok
    rw [ax] at deriv
    exact discharge (fun s hs => parents (.hol s) (List.mem_map.mpr ⟨s,hs,rfl⟩)) deriv

theorem tooth_wrong_join {base : List Sequent} {x y y' z : Boundary} {n k : Nat}
    (wrong : y ≠ y') : ¬ Layer base [.seq n x y, .step y' z] (.seq k x z) := by
  intro layer
  generalize eq : [Claim.seq n x y, Claim.step y' z] = xs at layer
  cases layer
  · cases eq
  · simp only [List.cons.injEq, Claim.seq.injEq, Claim.step.injEq] at eq
    exact wrong (eq.1.2.2.trans eq.2.1.1.symm)

/-- The two exports have one ambient theory and the guest must
    authenticate their order. A pair is not itself a HOL sequent. -/
theorem pair_exact {base : List Sequent} {xs : List Claim} {a b : Sequent} :
    Layer base xs (.holPair a b) ↔ xs = [.hol a, .hol b] := by
  constructor
  · intro layer
    cases layer
    rfl
  · rintro rfl
    exact .pair

example : Layer [] [] (.hol (decL (exArena 1) exTables 10,
    decTm (exArena 1) exTables 9)) :=
  .hol (d := exDag 1 0) (imports := []) ex_accepted rfl

open DagPcdAndMegacircuit
open Dsig.ConcreteSecurity Dsig.ConcreteSecurity.DagPcdQromUnionBound

/-- A single extraction log. Vertex identity denotes a whole checked
    interface and proof, never a bare digest. The verifier chooses the
    schema and the predicate independent of the log. -/
structure Log (V W Salt Digest : Type) where
  parents : V → List V
  rank : V → Nat
  decreases : ∀ v p, p ∈ parents v → rank p < rank v
  record : V → DagNodeRecord Claim W Salt
  commit : BusOpening Claim Salt → Digest
  openings : List (BusOpening Claim Salt)
  schema : Nat
  check : List Claim → W → Claim → Bool
  accepted : V → Prop

namespace Log
variable {V W Salt Digest : Type} (g : Log V W Salt Digest)

def output (v : V) : Claim := (g.record v).exportOpen.payload

def Checked (v : V) : Prop :=
  NodeStepVerified g.parents g.record g.commit g.openings g.schema g.check v

/-- The local bad event includes a missed child verification, even if
    the public statement of this node happens to be true. -/
def Failure (v : V) : Prop :=
  g.accepted v ∧ ¬ (g.Checked v ∧ ∀ p ∈ g.parents v, g.accepted p)

theorem wf : WellFounded (fun p v => p ∈ g.parents v) :=
  Subrelation.wf (r := InvImage (· < ·) g.rank)
    (fun {p v} h => g.decreases v p h)
    (InvImage.wf g.rank Nat.lt_wfRel.wf)

/-- Starting only with root acceptance, isolate a failed local check
    on the cone, exhibit a finite-log collision, or derive every claim.
    The refinement premise `refines` mentions just one invocation and its
    inputs. It does not grant validity of any parent. No `Log` instance
    discharges it; `GuestRefinement.counter_sound` reduces it to `extract`. -/
theorem sound (base : List Sequent)
    (refines : ∀ xs w out, g.check xs w out = true → Layer base xs out)
    (root : V) (ok : g.accepted root) :
    (∃ v, InCausalCone g.parents v root ∧ g.Failure v) ∨
    Nonempty (LogBusCollision g.commit g.openings) ∨
    ∀ v, InCausalCone g.parents v root → Valid base (g.output v) := by
  by_cases bad : ∃ v, InCausalCone g.parents v root ∧ g.Failure v
  · exact Or.inl bad
  right
  have unroll (v : V) (hv : InCausalCone g.parents v root) (accept : g.accepted v) :
      g.Checked v ∧ ∀ p ∈ g.parents v, g.accepted p :=
    Classical.byContradiction fun fail => bad ⟨v,hv,accept,fail⟩
  have cone (v : V) (hv : InCausalCone g.parents v root) : g.Checked v := by
    refine (unroll v hv ?_).1
    suffices ∀ u t, InCausalCone g.parents u t → InCausalCone g.parents t root →
        g.accepted t → g.accepted u from this v root hv (.refl _) ok
    intro u t path
    induction path with
    | refl => exact fun _ h => h
    | step edge _ ih =>
      intro reach pass
      exact ih (inCausalCone_trans (inCausalCone_parent edge) reach)
        ((unroll _ reach pass).2 _ edge)
  rcases dag_pcd_cone_sound_or_log_collision g.parents g.wf g.record g.commit
      g.openings g.schema g.check root cone with collision | authentic
  · exact Or.inl collision
  right
  intro v
  induction v using g.wf.induction with
  | h v ih =>
    intro hv
    apply (refines _ _ _ (authentic v hv)).sound
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact ih p hp (inCausalCone_trans (inCausalCone_parent hp) hv)

/-- An exact, duplicate-free enumeration of the cone. A diamond is
    charged once per vertex even though the same lemma feeds two edges. -/
structure Charges (root : V) where
  nodes : List V
  once : nodes.Nodup
  exactCone : ∀ v, v ∈ nodes ↔ InCausalCone g.parents v root
  cap : nodes.length ≤ 2^20

/-- `Log.sound` at the root, plus a sum bound: any per-vertex `err` at most
2^-148 over at most 2^20 charged vertices sums to at most 2^-128. -/
theorem budgeted (base : List Sequent)
    (refines : ∀ xs w out, g.check xs w out = true → Layer base xs out)
    (root : V) (ok : g.accepted root) (bill : g.Charges root)
    (err : V → Frac) (bound : ∀ v ∈ bill.nodes, err v ≤ Frac.twoNeg 148) :
    (Valid base (g.output root) ∨ (∃ v ∈ bill.nodes, g.Failure v) ∨
      Nonempty (LogBusCollision g.commit g.openings)) ∧
    fracSum (bill.nodes.map err) ≤ Frac.twoNeg 128 := by
  constructor
  · rcases g.sound base refines root ok with ⟨v,hv,hbad⟩ | collision | valid
    · exact Or.inr (Or.inl ⟨v,(bill.exactCone v).mpr hv,hbad⟩)
    · exact Or.inr (Or.inr collision)
    · exact Or.inl (valid root (.refl _))
  · apply fracSum_le_twoNeg _ 128 20 (by rw [List.length_map]; exact bill.cap)
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact bound v hv

end Log

/-! A checked diamond. The common fact is the β conversion P from
    ZkHol.Soundness. One branch deduces P = P, the other forwards P,
    then EQ_MP uses both. No axiom survives the join. -/
namespace Diamond

def arena : List Node :=
  exArena 1 ++ [⟨7,0,3,9,1⟩, ⟨7,0,11,9,0⟩]

def witness : Witness :=
  ⟨arena, exTables, [⟨8,10,10,0,0,0,0,0⟩, ⟨8,10,10,10,0,0,0,0⟩] ++ exMemo, [], []⟩

def imported (i : Nat) : Step := ⟨R_AXIOM,0,0,i,10,9,0,0,0,0⟩

def left : Dag :=
  ⟨witness, [(10,9)], [imported 0, ⟨R_DEDUCT,0,0,0,10,12,1,1,0,0⟩]⟩

def right : Dag := ⟨witness, [(10,9)], [imported 0]⟩

def join : Dag :=
  ⟨witness, [(10,12),(10,9)],
    [⟨R_AXIOM,0,0,0,10,12,0,0,0,0⟩, imported 1, ⟨R_EQMP,0,1,0,10,9,0,0,0,0⟩]⟩

def fact (i : Nat) : Sequent := (decL arena exTables 10, decTm arena exTables i)

theorem checked :
    Layer [] [] (.hol (fact 9)) ∧
    Layer [] [.hol (fact 9)] (.hol (fact 12)) ∧
    Layer [] [.hol (fact 9)] (.hol (fact 9)) ∧
    Layer [] [.hol (fact 12), .hol (fact 9)] (.hol (fact 9)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact .hol (d := { exDag 1 0 with w := { witness with memo := exMemo } })
      (h := 10) (c := 9) (imports := []) (by decide) rfl
  · exact .hol (d := left) (h := 10) (c := 12) (imports := [fact 9]) (by decide) rfl
  · exact .hol (d := right) (h := 10) (c := 9) (imports := [fact 9]) (by decide) rfl
  · exact .hol (d := join) (h := 10) (c := 9) (imports := [fact 12, fact 9]) (by decide) rfl

example : exports { join with axs := [(10,9),(10,12)] } 10 9 = false := by decide

theorem linked : Deriv [] (fact 9).1 (fact 9).2 := by
  obtain ⟨seed,l,r,j⟩ := checked
  have p := seed.sound (by simp)
  have lp := l.sound (by simpa using p)
  have rp := r.sound (by simpa using p)
  apply j.sound
  simp only [List.forall_mem_cons]
  exact ⟨lp,rp,by simp⟩

end Diamond

#assert_std_axioms Diamond.linked counter_trace leaf_exact discharge pair_exact Layer.sound Log.sound Log.budgeted

end PanZk.Zkvm.GuestInduction
