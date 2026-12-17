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

/-- The outputs that get a public word: those that are not constants. -/
def published (outs : List E) : List E := outs.filter fun e => (constOf e).isNone

def PathSpec.size (P : PathSpec) : Nat := P.atoms.length + (published P.outs).length

/-- The lowering accepts every condition and every output. -/
def PathSpec.Ok (P : PathSpec) : Bool :=
  P.conds.all (CondSupported P.atoms) && P.outs.all (Supported P.atoms)

def checkConds (ver : Version) : Inputs → List Cond → SlabM Inputs
  | ins, [] => pure ins
  | ins, c :: rest => compileCond ver ins c >>= fun ins' => checkConds ver ins' rest

/-- Bind each word to its expression: one row each. -/
def checkOuts (ver : Version) : Inputs → List (E × Nat) → SlabM Inputs
  | ins, [] => pure ins
  | ins, (e, i) :: rest => shareE ver ins e >>= fun r =>
      emitRow (SlabAndRow.eqLin r.1 (SlabLin.word i)) >>= fun _ => checkOuts ver r.2 rest

/-- The atoms, each held as its public word. -/
def atomIns (atoms : List E) (idx : List Nat) : Inputs := atoms.zip (idx.map SlabLin.word)

def lowerPath (P : PathSpec) : SlabM (WVec P.size) :=
  allocPubVec P.size >>= fun pub =>
  checkConds P.ver (atomIns P.atoms (pub.words.map (·.idx))) P.conds >>= fun ins =>
  checkOuts P.ver ins ((published P.outs).zip ((pub.words.map (·.idx)).drop P.atoms.length))
    >>= fun _ => pure pub

/-- The circuit of a path, when the lowering accepts it. -/
def pathCircuit? (P : PathSpec) : Option SlabCircuit :=
  if P.Ok then some (SlabM.build (lowerPath P)) else none

/-- The value of every output, from the published words after the atoms: a constant output
is its constant and has no word. -/
def outVals : List E → List (BitVec 64) → List (BitVec 64)
  | [], _ => []
  | e :: es, vs => match constOf e with
    | some c => c.toBitVec :: outVals es vs
    | none => vs.headD 0#64 :: outVals es vs.tail

def PathSpec.outputs (P : PathSpec) (vals : List (BitVec 64)) : List (BitVec 64) :=
  outVals P.outs (vals.drop P.atoms.length)

/-! ## Soundness -/

/-- The first published words are the atoms' values in `ρ`. -/
def AtomsHold (vals : List (BitVec 64)) (ρ : Env) (atoms : List E) : Prop :=
  ∀ k, k < atoms.length → vals.getD k 0#64 = ((atoms.getD k (.k 0)).eval ρ).toBitVec

/-- Every output's value, read from the published words, is the output expression's value. -/
def OutsHold (vals : List (BitVec 64)) (ρ : Env) (P : PathSpec) : Prop :=
  ∀ k, k < P.outs.length → (P.outputs vals).getD k 0#64 = ((P.outs.getD k (.k 0)).eval ρ).toBitVec

theorem outVals_hold (ρ : Env) : ∀ (outs : List E) (vs : List (BitVec 64)),
    (∀ k, k < (published outs).length →
      vs.getD k 0#64 = (((published outs).getD k (.k 0)).eval ρ).toBitVec) →
    ∀ k, k < outs.length → (outVals outs vs).getD k 0#64 = ((outs.getD k (.k 0)).eval ρ).toBitVec
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | e :: es, vs, h, k, hk => by
    cases hc : constOf e with
    | some c =>
      have hp : published (e :: es) = published es := by simp [published, hc]
      rw [hp] at h
      simp only [outVals, hc]
      match k with
      | 0 => simp [constOf_eval hc]
      | k + 1 => simpa using outVals_hold ρ es vs h k (by simpa using hk)
    | none =>
      have hp : published (e :: es) = e :: published es := by simp [published, hc]
      rw [hp] at h
      simp only [outVals, hc]
      match k with
      | 0 =>
        have := h 0 (by simp)
        cases vs <;> simpa using this
      | k + 1 =>
        simp only [List.getD_cons_succ, List.getD_cons_succ]
        refine outVals_hold ρ es vs.tail (fun j hj => ?_) k (by simpa using hk)
        have := h (j + 1) (by simpa using hj)
        simpa [List.getD_eq_getElem?_getD] using this

theorem checkConds_noPub (ver : Version) : ∀ (ins : Inputs) (cs : List Cond),
    NoPub (checkConds ver ins cs)
  | _, [] => NoPub.pure _
  | ins, c :: rest => NoPub.bind (compileCond_noPub ver ins c) fun i => checkConds_noPub ver i rest

theorem checkOuts_noPub (ver : Version) : ∀ (ins : Inputs) (os : List (E × Nat)),
    NoPub (checkOuts ver ins os)
  | _, [] => NoPub.pure _
  | ins, (e, _) :: rest => NoPub.bind (shareE_noPub ver ins e) fun r =>
      NoPub.bind (noPub_emitRow _) fun _ => checkOuts_noPub ver r.2 rest

theorem checkConds_sound (w : Nat → BitVec 64) (ver : Version) (ρ : Env) (hver : ρ.ver = ver)
    (K : List E) : ∀ (ins : Inputs) (cs : List Cond), InputsHold w ρ ins →
    (∀ k ∈ K, k ∈ ins.map Prod.fst) → (∀ c ∈ cs, CondSupported K c = true) →
    SlabSound w (checkConds ver ins cs) (fun r => (∀ c ∈ cs, c.holds ρ) ∧ Grows w ρ ins r)
  | ins, [], hins, _, _ => SlabSound.pure w _ ⟨by simp, Grows.refl hins⟩
  | ins, c :: rest, hins, hK, hs => by
    unfold checkConds
    have hc := hs c List.mem_cons_self
    simp only [CondSupported, Bool.and_eq_true] at hc
    apply (compileCond_sound w ver ρ hver ins hins c (by
      cases c
      simp only [CondSupported, Bool.and_eq_true]
      exact ⟨Supported_mono hK _ hc.1, Supported_mono hK _ hc.2⟩)).step
    intro i ⟨hh, hg⟩
    refine (checkConds_sound w ver ρ hver K i rest hg.1 (fun k hk => hg.2 k (hK k hk))
      fun c' h => hs c' (List.mem_cons_of_mem _ h)).weaken fun r ⟨hr, hg'⟩ => ⟨?_, hg.trans hg'⟩
    intro c' h
    rcases List.mem_cons.mp h with rfl | h
    · exact hh
    · exact hr c' h

theorem checkOuts_sound (w : Nat → BitVec 64) (ver : Version) (ρ : Env) (hver : ρ.ver = ver)
    (K : List E) : ∀ (ins : Inputs) (os : List (E × Nat)), InputsHold w ρ ins →
    (∀ k ∈ K, k ∈ ins.map Prod.fst) → (∀ p ∈ os, Supported K p.1 = true) →
    SlabSound w (checkOuts ver ins os) (fun _ => ∀ p ∈ os, w p.2 = (p.1.eval ρ).toBitVec)
  | _, [], _, _, _ => SlabSound.pure w _ (by simp)
  | ins, (e, i) :: rest, hins, hK, hs => by
    unfold checkOuts
    apply (shareE_sound w ver ρ hver ins hins e
      (Supported_mono hK e (hs _ List.mem_cons_self))).step; intro r ⟨hx, hg⟩
    apply (emitRow_sound w _).step; intro _ hrow
    refine (checkOuts_sound w ver ρ hver K r.2 rest hg.1 (fun k hk => hg.2 k (hK k hk))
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
    SlabSound w (checkConds P.ver (atomIns P.atoms (pub.words.map (·.idx))) P.conds >>= fun ins =>
      checkOuts P.ver ins ((published P.outs).zip ((pub.words.map (·.idx)).drop P.atoms.length))
        >>= fun _ => pure pub)
      (fun _ => (∀ c ∈ P.conds, c.holds ρ) ∧ OutsHold (pub.vals w) ρ P) := by
  simp only [PathSpec.Ok, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hc, ho⟩ := hok
  have hlen : (pub.words.map (·.idx)).length = P.atoms.length + (published P.outs).length := by
    simp [pub.len_eq, PathSpec.size]
  have hl2 : pub.words.length = P.atoms.length + (published P.outs).length := by
    simpa using hlen
  have hkeys : (atomIns P.atoms (pub.words.map (·.idx))).map Prod.fst = P.atoms :=
    List.map_fst_zip (by simp; omega)
  have hins : InputsHold w ρ (atomIns P.atoms (pub.words.map (·.idx))) := by
    intro e l hm
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hm
    simp only [atomIns, List.getElem_zip, List.getElem_map, Prod.mk.injEq] at hke
    obtain ⟨he, hl⟩ := hke
    simp only [atomIns, List.length_zip, List.length_map] at hk
    have := hin k (by omega)
    rw [vals_getD pub w k (by omega)] at this
    simp only [List.getElem_map] at this
    rw [← hl, eval_word, this, ← he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  apply (checkConds_sound w P.ver ρ hver P.atoms _ P.conds hins (by rw [hkeys]; exact fun k h => h)
    hc).step
  intro ins ⟨hconds, hg⟩
  apply (checkOuts_sound w P.ver ρ hver P.atoms ins _ hg.1
    (fun k hk => hg.2 k (by rw [hkeys]; exact hk)) ?_).step
  · intro _ houts
    apply SlabSound.pure
    refine ⟨hconds, outVals_hold ρ P.outs _ (fun k hk => ?_)⟩
    have hm : ((published P.outs)[k], (pub.words.map (·.idx))[P.atoms.length + k]'(by omega)) ∈
        (published P.outs).zip ((pub.words.map (·.idx)).drop P.atoms.length) := by
      apply List.mem_iff_getElem.mpr
      refine ⟨k, by simp; omega, ?_⟩
      simp
    have := houts _ hm
    simp only at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
      vals_getD pub w _ (by omega), this, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk]
    rfl
  · intro p hp
    have := (List.of_mem_zip hp).1
    exact ho p.1 (List.mem_filter.mp this).1

/-- **The path circuit's statement.** Every witness satisfying `lowerPath P` publishes words such
that, for every environment of the path's version whose atoms are the published atom words, the
path's conditions hold and every output read from the published words (`PathSpec.outputs`) is
the output's value. `hok` is the lowering's acceptance, a computation. -/
theorem lowerPath_sound (w : Nat → BitVec 64) (P : PathSpec) (hok : P.Ok = true) :
    SlabSoundPub w (lowerPath P) (fun pub => pub.vals w)
      (fun pub => ∀ ρ : Env, ρ.ver = P.ver → AtomsHold (pub.vals w) ρ P.atoms →
        (∀ c ∈ P.conds, c.holds ρ) ∧ OutsHold (pub.vals w) ρ P) := by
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
          (∀ c ∈ P.conds, c.holds ρ) ∧ OutsHold (pub.vals w) ρ P))).weaken ?_
    · simp only [SlabM.run_bind, SlabM.run_pure]
    · rintro r ⟨rfl, h⟩
      exact h

/-- **What a satisfying assignment of a path circuit establishes.** For a circuit the lowering
built (`hc`, a computation) and any public words `pubIo` and witness `w` satisfying it (`hsat`,
what the proof system's verifier establishes), and any environment of the path's version
(`hver`) whose atoms are the first published words (`hin`, which the receiver checks against
its input): the path's conditions hold and every output read from the published words is the
output's value. -/
theorem pathCircuit_sound {P : PathSpec} {c : SlabCircuit} (hc : pathCircuit? P = some c)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : c.Sat pubIo w) (ρ : Env)
    (hver : ρ.ver = P.ver) (hin : AtomsHold pubIo ρ P.atoms) :
    (∀ c ∈ P.conds, c.holds ρ) ∧ OutsHold pubIo ρ P := by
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

/-! 11 atom words and 2 output words (the constant `r0 = 0` has none); the comparison commits
one carry word and each arithmetic output one; rows: 2 for the comparison, 1 per key equality,
1 per sum, 1 per output binding. -/
#guard transferShape.Ok
#guard transferShape.atoms.length = 11
#guard transferShape.cost = (16, 10, 0)

end SolanaLift.Path
