-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleMachineRing
import PanZk.Zkvm.CycleRenewWeight
import PanZk.Zkvm.CycleRenewMaskPorts
import PanZk.Zkvm.CycleRenewMaskLanes
import PanZk.Zkvm.CycleRenewCubic
import PanZk.Zkvm.CycleRenewPcsRows

/-! # From installed Machine pieces to a decided Renew

The knowledge obligation returns the actual segments of a Base and its
statement. The receiver test runs on local segment zero of Carry and
local segment zero of Work, including all links between the two. The
deferred equality comes from the Cycle decision. Extraction for Step
and for both Join kinds, replay and exceptional events remain explicit.
-/
namespace PanZk.Zkvm.CycleMachineRenew

open CycleVerifiedStep CycleBase CycleSound CycleCounter CycleWork LineFold CycleRenew
open Dsig.Sheetpan (Seg)
open CycleMachineRing (state)

set_option autoImplicit false

variable {A D : Type} {u : Setup A} {header : List UInt64} {r : Recording}

/-- A Base table, with the additional inputs used by its registration. -/
structure Base (D : Type) where
  work : Nat → Seg
  leaf : Nat → Seg
  carry : Nat → Seg
  statement : Nat → UInt64
  data : D

abbrev Test (D : Type) := Seg → Seg → D → Bool

def Base.check (d : Base D) (u : Setup A) (r : Recording) (test : Test D) : Bool :=
  Recording.checked u.b.work d.work d.statement &&
  Recording.connected u.b.work d.work &&
  Recording.checked u.b.leafPiece d.leaf d.statement &&
  Recording.checked (Dsig.Sheetpan.Carry.template.piece
    (r.params u.P.g (carryAt u.b.leaf))) d.carry d.statement &&
  test (d.carry 0) (d.work 0) d.data

/-- External extraction, scoped to recorded and accepted proofs. No
evaluator equation, approved leaf or successful history is requested. -/
abbrev Sources (u : Setup A) (r : Recording) (test : Test D) :=
  ∀ (κ : Kind) tape a f n y π,
    u.P.recorded tape (u.ds κ.index) a f n y (CyclePool.heldOf π) →
    u.pool.parts.verifier.accepts (u.ds κ.index) π →
    u.other ∨ match κ with
      | .base => ∃ d : Base D, d.check u r test = true ∧
          f = statementFrame d.statement u.b.pos u.b.p.stateOut.length u.b.p.pub.length u.b.pad ∧
          n = countOf d.statement (sizeAt u.b.leaf) ∧ y = carryOf d.statement (carryAt u.b.leaf)
      | .step => u.witness r .step tape a f n y
      | .join op => u.witness r (.join op) tape a f n y

theorem extract {test : Test D} (layout : u.Layout r) (base : u.b.p = ports)
    (read : ∀ w work d, test w work d = true → r.checks (state work) w)
    (sources : Sources u r test) : u.Extraction r := by
  apply u.extract r layout
  intro κ tape a f n y π rec ac
  rcases sources κ tape a f n y π rec ac with bad | found
  · exact .inl bad
  right
  cases κ with
  | step => exact found
  | join op => exact found
  | base =>
    obtain ⟨d,ok,hf,hn,hy⟩ := found
    simp only [Base.check, Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨hw,hl⟩,hp⟩,hc⟩,ht⟩ := ok
    refine ⟨d.work, d.leaf, d.carry, d.statement, hw, hl, hp, hc, ?_, hf, hn, hy⟩
    rw [base]
    exact read _ _ _ ht

def small (header : List UInt64) : Test Unit :=
  fun w work _ => CycleMachineRing.run false header w work

theorem renew_small (h : Installed u header)
    (sources : Sources u (CycleRenewLeaf.recording header) (small header))
    {a : A} {kind : Kind} {count : Counter} {b t : E}
    {pub ctx : List Word} (len : pub.length = 37)
    (ok : u.accepted (CycleRenewLeaf.recording header) a (expected pub ctx) kind count b t)
    (good : ¬ u.bad) (clean : ¬ u.lineBad (CycleRenewLeaf.recording header) b t) :
    kind = .step ∧ value count = 1 ∧ Consumed (pub ++ ctx) ctx (pub ++ zero4) ∧
    (∀ x y, ¬ Relation step ports (pub ++ zero4) x y) ∧
    ∃ w, CycleRenewLeaf.tape (CycleRenewLeaf.absorb header (pub ++ ctx) w) w
        CycleRenewLeaf.calls {} 0 0 ∧
      (w (CycleRenewLeaf.draw 110 0) &&& 1048575) = 0 ∧ CycleRenewLeaf.cleanSlots w ∧
      CycleRenewLeaf.slot w 608 = CycleRenewLeaf.pack
        (CycleRenewLeaf.reduce (CycleRenewLeaf.lane w) (CycleRenewLeaf.challenge w) 6 0) :=
  CycleRenew.renew h (extract h.layout h.base (fun _ _ _ e =>
    CycleMachineRing.sound (expanded := false) e) sources) len ok good clean

/-- Fix every address vector before quantifying over proofs. Only the
path segment varies with the witness. The single scalar table is shared
by the folds, mask and PCS. -/
structure Params where
  ps : List Nat
  ms : List Nat
  lv : Nat
  broadcasts : List Nat
  coeff : List Nat
  pack : Nat
  lane : Nat
  last : Nat
  expected : Nat

def Params.input (p : Params) (tree : Seg) : CycleRenewPcsRows.Input :=
  ⟨tree,p.lv,p.ps,p.broadcasts,p.coeff,p.pack,p.lane,p.last,p.expected⟩

def expanded (header : List UInt64) (p : Params) : Test Seg := fun w work tree =>
  CycleMachineRing.run true header w work &&
  CycleRenewCubic.ports p.ps &&
  CycleRenewMaskPorts.check p.ps p.ms w &&
  CycleRenewPcsRows.check w (p.input tree)

theorem read (eval : (ι → E) → E) {p : Params} {w work tree : Seg}
    (ok : expanded header p w work tree = true) :
    (CycleRenewExpanded.recording header eval).checks (state work) w ∧
      CycleRenewPcsRows.Installed w (p.input tree) ∧ CycleRenewMaskLanes.result p.ms w := by
  simp only [expanded, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨ring,folds⟩,mask⟩,pcs⟩ := ok
  have h := CycleRenewPcsRows.installed w _ pcs
  have copy := CycleMachineRing.public_words (Bool.and_eq_true_iff.mp ring).1
  exact ⟨⟨CycleMachineRing.sound ring, CycleRenewCubic.sound _ _ h.scalar folds,
    copy.1, copy.2, CycleRenewMaskPorts.sound _ _ _ mask, CycleRenewPcsRows.checked _ _ pcs⟩,
    h, CycleRenewMaskLanes.sound _ _ _ mask⟩

theorem expanded_extract {p : Params} {eval : (ι → E) → E} (h : Installed u header true)
    (sources : Sources u (CycleRenewExpanded.recording header eval) (expanded header p)) :
    u.Extraction (CycleRenewExpanded.recording header eval) :=
  extract (CycleRenewExpanded.layout h) h.base (fun _ _ _ ok => (read eval ok).1) sources

open CycleRenewWeight (receiver d12)
open CycleRenewMask (statement streams bankTerms bankValue replayRows accepted missed)

/-- The existing D12 caller invokes CycleRenewExpanded.renew with the
pinned evaluator. Here its extraction input comes from the emitted pieces,
their registration checks and the explicitly replayed intermediate wires. -/
theorem renew (p : Params) (c : TransparentHiding.Circuit)
    (pinned : BankedSpendReceiver.pins c = true)
    (h : Installed u (c.header.map UInt64.ofNat) true)
    (sources : Sources u (receiver c) (expanded (c.header.map UInt64.ofNat) p))
    {a : A} {kind : Kind} {b t : E}
    {pub ctx : List Word} (len : pub.length = 37)
    (y : Carry ι) (π : CycleUnified.ChildProof (CyclePool.ForestHeld ι × E))
    (sh : Dsig.Verifier.UnifiedDyn.Shape) (k : KeyWeight.Key) (o : Dsig.Verifier.UnifiedDyn.Out E)
    (tag : kind.index = 1) (lo : y.x 220 = 0) (hi : y.x 221 = 0)
    (hk : u.P.key (u.ds 1) = some (sh, k))
    (bound : π.pins = pins (u.keys (receiver c)) (expected pub ctx) y)
    (replay : u.P.recorded [t,b] (u.ds 1) a (expected pub ctx) one y (CyclePool.heldOf π))
    (unified : Dsig.Verifier.UnifiedDyn.dyn u.P.node u.P.inv u.P.emb sh π.priors
      π.pins π.pf π.ch
      (k.correction u.P.consts (CycleUnified.native k k.taps u.P.g.lift o.coords))
      (k.weight u.P.consts (CycleUnified.native k k.taps u.P.g.lift o.coords)) = some o)
    (held : u.P.held (u.ds 1) π.rest.1 π.priors)
    (opening : π.rest.2 = ForestRound.pair π.rest.1.table π.rest.1.weight u.idx)
    (table : π.rest.2 = o.tableVal)
    (last : y.val = lerp
      ((CycleResidualSound.mapsAt u.P (u.ds 0)).weight y.x +
        y.mix * (CycleResidualSound.mapsAt u.P (u.ds 0)).correction y.x)
      (CycleRenewWeight.eval c.prod c.linear y.x) (y.x 182))
    (good : ¬ u.bad) (clean : ¬ u.lineBad (receiver c) b t) :
    kind = .step ∧ value one = 1 ∧ Consumed (pub ++ ctx) ctx (pub ++ zero4) ∧
    (∀ x y, ¬ Relation step ports (pub ++ zero4) x y) ∧
    ∃ w, statement w = pub ∧
      CycleRenewPcs.accepts w (TransparentRun.extAt (F := Dsig.BinField.bin192) (streams w) 0 735) ∧
      CycleRenewLeaf.slot w CycleRenewMask.valueSlot =
        CycleRenewWeight.eval c.prod c.linear ((receiver c).point u.P.g w) ∧
      (replayRows w c.prod c.linear = true →
        ∀ table, Dsig.Spine.wordTrue table (bankTerms w) = bankValue w →
          accepted w c.prod c.linear table ∨ missed w table) := by
  rw [bound] at unified
  rw [CycleRenewWeight.pinned c pinned] at last
  have sel : z u.P.g = 182 := by apply Fin.ext; change 198 - u.P.g.lift = 182; rw [h.lift]
  have ok := u.terminal (receiver c) a (expected pub ctx) kind b t y π sh k o
    tag lo hi hk bound replay unified held opening table (by rw [sel]; exact last)
  exact CycleRenewWeight.renew c pinned h (expanded_extract (eval := d12) h sources) len ok good clean

/-- Retain the table when eliminating the two cuts. Changing only the
receiver checks leaves all four keys, the evaluator and the public
decision unchanged. -/
private def retain (r : Recording) (test : Test D) : Recording :=
  { r with checks := fun s w => ∃ work d, s = state work ∧ test w work d = true }

private theorem first {test : Test D} (layout : u.Layout r) (base : u.b.p = ports)
    (sources : Sources u r test)
    {a : A} {kind : Kind} {count : Counter} {b t : E} {f : Frame}
    (ok : u.accepted r a f kind count b t) (good : ¬ u.bad) (clean : ¬ u.lineBad r b t) :
    ∃ w work d, test w work d = true ∧ u.step (state work) f.pub f.state ∧
      CycleRenewLeaf.slot w r.valueSlot = r.eval (r.point u.P.g w) := by
  have l : u.Layout (retain r test) :=
    ⟨layout.geometry, layout.short, layout.distinct, layout.found, layout.width, layout.state,
     layout.same, layout.copies, layout.mul, layout.inputs, layout.ports, layout.jstate,
     layout.jinputs, layout.jmul, layout.jports, layout.binary, layout.shared,
     layout.gs, layout.gj, layout.gp⟩
  have src : Sources u (retain r test) test := by
    intro κ tape a f n y π rec ac
    have hs := sources κ tape a f n y π rec ac
    cases κ with
    | base | step => exact hs
    | join op => cases op <;> exact hs
  have ext := extract l base (fun _ work d h => ⟨work,d,rfl,h⟩) src
  obtain ⟨s, ⟨w,⟨work,d,rfl,e⟩,hold⟩,stepRun,_⟩ := u.first_step _ l ext ok good clean
  exact ⟨w,work,d,e,stepRun,hold⟩

/-- Same-segment version. The public lanes and the restored path and
opening regions all refer to the very segment whose weight was decided.
In particular, there is no choice of a different table for the PCS. -/
theorem renew_installed (p : Params) (h : Installed u header true)
    (sources : Sources u (CycleRenewExpanded.recording header d12) (expanded header p))
    {a : A} {kind : Kind} {count : Counter} {b t : E}
    {pub ctx : List Word} (len : pub.length = 37)
    (ok : u.accepted (CycleRenewExpanded.recording header d12) a (expected pub ctx) kind count b t)
    (good : ¬ u.bad) (clean : ¬ u.lineBad (CycleRenewExpanded.recording header d12) b t) :
    kind = .step ∧ value count = 1 ∧ Consumed (pub ++ ctx) ctx (pub ++ zero4) ∧
    (∀ x y, ¬ Relation step ports (pub ++ zero4) x y) ∧
    ∃ w work tree, state work = pub ++ ctx ∧ expanded header p w work tree = true ∧
      CycleRenewPcsRows.Installed w (p.input tree) ∧ CycleRenewMaskLanes.result p.ms w ∧
      CycleRenewLeaf.tape (CycleRenewLeaf.absorb header (pub ++ ctx) w) w
        CycleRenewLeaf.calls {} 0 0 ∧
      (w (CycleRenewLeaf.draw 110 0) &&& 1048575) = 0 ∧ CycleRenewLeaf.cleanSlots w ∧
      statement w = pub ∧ CycleRenewMask.result w ∧ CycleRenewPcs.result w ∧
      CycleRenewPcs.accepts w (TransparentRun.extAt (F := Dsig.BinField.bin192) (streams w) 0 735) ∧
      CycleRenewLeaf.slot w CycleRenewMask.valueSlot =
        d12 ((CycleRenewExpanded.recording header d12).point u.P.g w) := by
  obtain ⟨w,work,tree,e,run,held⟩ :=
    first (CycleRenewExpanded.layout h) h.base sources ok good clean
  unfold Setup.step at run
  rw [h.program, h.stepPorts, h.hashes, CycleLanes.Hashed.relation_nil] at run
  have got : Consumed (state work) ctx (pub ++ zero4) := consume run
  have same := got.recover
  rw [← len, List.take_left] at same
  obtain ⟨checks,installed,lanes⟩ := read d12 e
  rw [same] at checks got
  obtain ⟨⟨tape,grinding,hz,firstRows⟩,⟨dst,rows⟩,ties,_,mask,pcs⟩ := checks
  have m := CycleRenewMask.sound w (CycleRenewMask.checked w mask)
  have q := CycleRenewPcs.sound w (CycleRenewPcs.checked w pcs)
  have ring := CycleRenewLeaf.Expanded.ring (CycleRenewLeaf.readLanes w firstRows)
    (CycleRenewLeaf.Expanded.checked w dst rows)
  exact ⟨ok.1, by rw [ok.2.1]; exact one_value, got, no_replay got,
    w,work,tree,same,e,installed,lanes,tape,grinding,hz,CycleRenewExpanded.stated len ties m,
    m,q,CycleRenewPcs.received w q hz ring,held⟩

#assert_std_axioms extract renew_small read expanded_extract renew renew_installed

end PanZk.Zkvm.CycleMachineRenew
