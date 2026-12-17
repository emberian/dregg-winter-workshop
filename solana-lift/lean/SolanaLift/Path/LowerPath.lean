import SolanaLift.Path.LowerCond

/-!
# The circuit of one lifted path

A path, for the circuit, is a version, the conditions the executor recorded and the expressions
whose values it exposes (`PathSpec`). `lowerPath` publishes, in this order, one word per atom of
those expressions (`PathSpec.atoms`: every input read `rd w o`, input byte `byte j` and free
parameter `var i` they mention) and one word per exposed expression; it asserts every condition
(`compileCond`) and binds every exposed word to its expression's lowered form (one row each).
No other word is public, and linear work commits no word (`LowerWord`).

`lowerPath_sound`: every witness satisfying the circuit publishes words such that, for every
environment of the path's version whose atoms are the published atom words, the conditions hold
and the published outputs are the expressions' values. `pathCircuit?` builds the circuit only
when the lowering accepts every expression (`PathSpec.Ok`); `pathCircuit_sound` is the statement
about the built circuit's satisfying assignments.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.Decompile Trjitt.Decompile.Sym
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256

set_option autoImplicit false

/-! ## Atoms -/

def addU (l : List E) (x : E) : List E := if x ∈ l then l else l ++ [x]

/-- `l` with the atoms `compileE` reads in `e` appended. -/
def atomsOf : E → List E → List E
  | .k _, l => l
  | e@(.var _), l => addU l e
  | e@(.byte _), l => addU l e
  | e@(.rd _ _), l => addU l e
  | .bsel _ v, l => atomsOf v l
  | .cat wd b0 b1 b2 b3 b4 b5 b6 b7, l =>
    let n := wd.bytes.toNat
    let l := atomsOf b0 l
    let l := if 1 < n then atomsOf b1 l else l
    let l := if 2 < n then atomsOf b2 l else l
    let l := if 3 < n then atomsOf b3 l else l
    let l := if 4 < n then atomsOf b4 l else l
    let l := if 5 < n then atomsOf b5 l else l
    let l := if 6 < n then atomsOf b6 l else l
    if 7 < n then atomsOf b7 l else l
  | .alu _ _ _ a b, l => atomsOf b (atomsOf a l)
  | .endian _ a, l => atomsOf a l

def condAtoms : Cond → List E → List E
  | .jcc _ _ a b _, l => atomsOf b (atomsOf a l)

/-! ## The path circuit -/

structure PathSpec where
  ver : Version
  conds : List Cond
  outs : List E

def PathSpec.atoms (P : PathSpec) : List E :=
  P.outs.foldl (fun l e => atomsOf e l) (P.conds.foldl (fun l c => condAtoms c l) [])

def PathSpec.size (P : PathSpec) : Nat := P.atoms.length + P.outs.length

/-- The lowering accepts every condition and every output. -/
def PathSpec.Ok (P : PathSpec) : Bool :=
  P.conds.all (CondSupported P.atoms) && P.outs.all (Supported P.atoms)

def checkConds (ver : Version) (ins : Inputs) : List Cond → SlabM Unit
  | [] => pure ()
  | c :: rest => do
    compileCond ver ins c
    checkConds ver ins rest

/-- Bind each word to its expression: one row each. -/
def checkOuts (ver : Version) (ins : Inputs) : List (E × Nat) → SlabM Unit
  | [] => pure ()
  | (e, i) :: rest => do
    let x ← compileE ver ins e
    emitRow (SlabAndRow.eqLin x (SlabLin.word i))
    checkOuts ver ins rest

def lowerPath (P : PathSpec) : SlabM (WVec P.size) := do
  let pub ← allocPubVec P.size
  checkConds P.ver (P.atoms.zip (pub.words.map (·.idx))) P.conds
  checkOuts P.ver (P.atoms.zip (pub.words.map (·.idx)))
    (P.outs.zip ((pub.words.map (·.idx)).drop P.atoms.length))
  return pub

/-- The circuit of a path, when the lowering accepts it. -/
def pathCircuit? (P : PathSpec) : Option SlabCircuit :=
  if P.Ok then some (SlabM.build (lowerPath P)) else none

/-! ## Soundness -/

/-- The first published words are the atoms' values in `ρ`. -/
def AtomsHold (vals : List (BitVec 64)) (ρ : Env) (atoms : List E) : Prop :=
  ∀ k, k < atoms.length → vals.getD k 0#64 = ((atoms.getD k (.k 0)).eval ρ).toBitVec

/-- The published outputs, after the atoms, are the outputs' values in `ρ`. -/
def OutsHold (vals : List (BitVec 64)) (ρ : Env) (n : Nat) (outs : List E) : Prop :=
  ∀ k, k < outs.length → vals.getD (n + k) 0#64 = ((outs.getD k (.k 0)).eval ρ).toBitVec

theorem checkConds_noPub (ver : Version) (ins : Inputs) : ∀ cs : List Cond, NoPub (checkConds ver ins cs)
  | [] => NoPub.pure _
  | _ :: rest => NoPub.bind (compileCond_noPub _ _ _) fun _ => checkConds_noPub ver ins rest

theorem checkOuts_noPub (ver : Version) (ins : Inputs) :
    ∀ os : List (E × Nat), NoPub (checkOuts ver ins os)
  | [] => NoPub.pure _
  | _ :: rest => NoPub.bind (compileE_noPub _ _ _) fun _ =>
      NoPub.bind (noPub_emitRow _) fun _ => checkOuts_noPub ver ins rest

theorem checkConds_sound (w : Nat → BitVec 64) (ver : Version) (ρ : Env) (hver : ρ.ver = ver)
    (ins : Inputs) (hins : InputsHold w ρ ins) : ∀ cs : List Cond,
    (∀ c ∈ cs, CondSupported (ins.map Prod.fst) c = true) →
    SlabSound w (checkConds ver ins cs) (fun _ => ∀ c ∈ cs, c.holds ρ)
  | [], _ => SlabSound.pure w _ (by simp)
  | c :: rest, hs => by
    unfold checkConds
    apply (compileCond_sound w ver ρ hver ins hins c (hs c List.mem_cons_self)).step; intro _ hc
    refine (checkConds_sound w ver ρ hver ins hins rest
      fun c' h => hs c' (List.mem_cons_of_mem _ h)).weaken fun _ hr => ?_
    intro c' h
    rcases List.mem_cons.mp h with rfl | h
    · exact hc
    · exact hr c' h

theorem checkOuts_sound (w : Nat → BitVec 64) (ver : Version) (ρ : Env) (hver : ρ.ver = ver)
    (ins : Inputs) (hins : InputsHold w ρ ins) : ∀ os : List (E × Nat),
    (∀ p ∈ os, Supported (ins.map Prod.fst) p.1 = true) →
    SlabSound w (checkOuts ver ins os) (fun _ => ∀ p ∈ os, w p.2 = (p.1.eval ρ).toBitVec)
  | [], _ => SlabSound.pure w _ (by simp)
  | (e, i) :: rest, hs => by
    unfold checkOuts
    apply (compileE_sound w ver ρ hver ins hins e (hs _ List.mem_cons_self)).step; intro x hx
    apply (emitRow_sound w _).step; intro _ hrow
    refine (checkOuts_sound w ver ρ hver ins hins rest
      fun p h => hs p (List.mem_cons_of_mem _ h)).weaken fun _ hr => ?_
    intro p h
    rcases List.mem_cons.mp h with rfl | h
    · rw [eqLin_sat_iff, eval_word, hx] at hrow
      exact hrow.symm
    · exact hr p h

theorem SlabSound.and {w : Nat → BitVec 64} {α : Type} {m : SlabM α} {P Q : α → Prop}
    (h1 : SlabSound w m P) (h2 : SlabSound w m Q) : SlabSound w m (fun a => P a ∧ Q a) :=
  ⟨fun s hs => ⟨h1.hold s hs, h2.hold s hs⟩⟩

theorem vals_getD {n : Nat} (pub : WVec n) (w : Nat → BitVec 64) (k : Nat)
    (hk : k < pub.words.length) :
    (pub.vals w).getD k 0#64 = w ((pub.words.map (·.idx))[k]'(by simpa using hk)) := by
  simp [WVec.vals, List.getD_eq_getElem?_getD, hk, WWord.val]

theorem lowerPath_body_sound (w : Nat → BitVec 64) (P : PathSpec) (hok : P.Ok = true)
    (pub : WVec P.size) (ρ : Env) (hver : ρ.ver = P.ver) (hin : AtomsHold (pub.vals w) ρ P.atoms) :
    SlabSound w (do
      checkConds P.ver (P.atoms.zip (pub.words.map (·.idx))) P.conds
      checkOuts P.ver (P.atoms.zip (pub.words.map (·.idx)))
        (P.outs.zip ((pub.words.map (·.idx)).drop P.atoms.length))
      return pub)
      (fun _ => (∀ c ∈ P.conds, c.holds ρ) ∧ OutsHold (pub.vals w) ρ P.atoms.length P.outs) := by
  simp only [PathSpec.Ok, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hc, ho⟩ := hok
  have hlen : (pub.words.map (·.idx)).length = P.atoms.length + P.outs.length := by
    simp [pub.len_eq, PathSpec.size]
  have hkeys : (P.atoms.zip (pub.words.map (·.idx))).map Prod.fst = P.atoms :=
    List.map_fst_zip (by omega)
  have hins : InputsHold w ρ (P.atoms.zip (pub.words.map (·.idx))) := by
    intro e i hm
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hm
    simp only [List.getElem_zip, Prod.mk.injEq] at hke
    obtain ⟨he, hi⟩ := hke
    simp only [List.length_zip] at hk
    have := hin k (by omega)
    rw [vals_getD pub w k (by simp at hlen; omega)] at this
    rw [← hi, this, ← he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  apply (checkConds_sound w P.ver ρ hver _ hins P.conds (by rw [hkeys]; exact hc)).step
  intro _ hconds
  apply (checkOuts_sound w P.ver ρ hver _ hins _ ?_).step
  · intro _ houts
    apply SlabSound.pure
    refine ⟨hconds, fun k hk => ?_⟩
    have hm : (P.outs[k], (pub.words.map (·.idx))[P.atoms.length + k]'(by omega)) ∈
        P.outs.zip ((pub.words.map (·.idx)).drop P.atoms.length) := by
      apply List.mem_iff_getElem.mpr
      have hl2 : pub.words.length = P.atoms.length + P.outs.length := by simpa using hlen
      refine ⟨k, by simp; omega, ?_⟩
      simp
    have := houts _ hm
    simp only at this
    rw [vals_getD pub w _ (by simp at hlen; omega), this, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk]
    rfl
  · intro p hp
    rw [hkeys]
    exact ho p.1 (List.of_mem_zip hp).1

/-- **The path circuit's statement.** Every witness satisfying `lowerPath P` publishes words such
that, for every environment of the path's version whose atoms are the published atom words, the
path's conditions hold and the published outputs are the outputs' values. `hok` is the
lowering's acceptance, a computation. -/
theorem lowerPath_sound (w : Nat → BitVec 64) (P : PathSpec) (hok : P.Ok = true) :
    SlabSoundPub w (lowerPath P) (fun pub => pub.vals w)
      (fun pub => ∀ ρ : Env, ρ.ver = P.ver → AtomsHold (pub.vals w) ρ P.atoms →
        (∀ c ∈ P.conds, c.holds ρ) ∧ OutsHold (pub.vals w) ρ P.atoms.length P.outs) := by
  unfold lowerPath
  refine SlabSoundPub.then_priv (allocPubVec_pubSound w P.size) ?_ (fun _ _ => ?_) ?_
  · intro pub s
    exact (NoPub.bind (checkConds_noPub _ _ _) fun _ => NoPub.bind (checkOuts_noPub _ _ _) fun _ =>
      NoPub.pure _) s
  · simp only [SlabM.run_bind, SlabM.run_pure]
  · intro pub _
    refine (SlabSound.and (⟨fun s _ => ?_⟩ : SlabSound w _ (fun r => r = pub))
      (⟨fun s hs ρ hver hin => (lowerPath_body_sound w P hok pub ρ hver hin).hold s hs⟩ :
        SlabSound w _ (fun _ => ∀ ρ : Env, ρ.ver = P.ver → AtomsHold (pub.vals w) ρ P.atoms →
          (∀ c ∈ P.conds, c.holds ρ) ∧ OutsHold (pub.vals w) ρ P.atoms.length P.outs))).weaken ?_
    · simp only [SlabM.run_bind, SlabM.run_pure]
    · rintro r ⟨rfl, h⟩
      exact h

/-- **What a satisfying assignment of a path circuit establishes.** For a circuit the lowering
built (`hc`, a computation) and any public words `pubIo` and witness `w` satisfying it (`hsat`,
what the proof system's verifier establishes), and any environment of the path's version
(`hver`) whose atoms are the first published words (`hin`, which the receiver checks against
its input): the path's conditions hold and the published outputs are the outputs' values. -/
theorem pathCircuit_sound {P : PathSpec} {c : SlabCircuit} (hc : pathCircuit? P = some c)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : c.Sat pubIo w) (ρ : Env)
    (hver : ρ.ver = P.ver) (hin : AtomsHold pubIo ρ P.atoms) :
    (∀ c ∈ P.conds, c.holds ρ) ∧ OutsHold pubIo ρ P.atoms.length P.outs := by
  unfold pathCircuit? at hc
  split at hc
  · rename_i hok
    cases hc
    obtain ⟨hpub, hP⟩ := SlabM.run_sound (lowerPath_sound w P hok) hsat
    rw [hpub] at hin ⊢
    exact hP ρ hver hin
  · cases hc

/-! ## Cost -/

/-- Committed words, AND rows and multiplication rows of a path's circuit. -/
def PathSpec.cost (P : PathSpec) : Nat × Nat × Nat :=
  let c := SlabM.build (lowerPath P)
  (c.numWords, c.andRows.length, c.mulRows.length)

/-- A transfer-shaped path, written by hand (not executed from a program): the source balance
at input offset 0 covers the amount at offset 16 (`jcc .lt … false`), the two 32-byte owner keys
at offsets 32 and 64 agree (four `u64` equalities), and the path writes the debited source and
the credited destination (offset 8) and returns 0. -/
def transferShape : PathSpec :=
  let rd := fun o => E.rd .b8 o
  { ver := .v2
    conds := .jcc false .lt (rd 0) (rd 16) false ::
      (List.range 4).map fun i => .jcc false .eq (rd (32 + 8 * i)) (rd (64 + 8 * i)) true
    outs := [.k 0, .alu false false .sub (rd 0) (rd 16), .alu false false .add (rd 8) (rd 16)] }

/-! 11 atom words and 3 output words; the comparison commits one carry word and each
arithmetic output one; rows: 2 for the comparison, 1 per key equality, 1 per sum, 1 per output
binding. -/
#guard transferShape.Ok
#guard transferShape.atoms.length = 11
#guard transferShape.cost = (17, 11, 0)

end SolanaLift.Path
