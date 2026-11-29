import PanZk.Compile.Recognize
import PanZk.Compile.PortMap
import PanZk.Compile.PanCorrect
import PanZk.Compile.ProcCheck
import PanZk.Compile.FragCheck
import PanZk.Pancake.Check
import PanZk.Compile.CrepSem
import Dsig.Tooth

/-! # The artifacts `panzk-emit` writes, and what they are

`buildArtifact` and `buildPanArtifact` compute, for a `crep-eval` or `pan-eval` vector, the
descriptor bytes, pin, witness text and port map text that `panzk-emit` writes. Each runs a front
end (`crepFront`, `panFront`) that reads the vector into the objects the compiler's theorems are
about and checks the hypotheses of those theorems that are not theorems themselves, then
`regionArtifact` on the region.

`buildArtifact_spec` and `buildPanArtifact_spec` say what an emitted artifact is: the bytes are
the canonical encoding of `compileDescriptor` (`panDescriptor`) of the statement read from the
vector, they decode back to that descriptor, every hypothesis of `compile_sound` and
`compile_complete` (`pan_sound` and `pan_complete`) holds, and the witness file prints the public
columns `statementOf` (`panStatement`) is defined from together with the committed columns of
dsig's honest witness, which satisfies the descriptor. `emitted_sound` and `emitted_pan_sound`
then say what a satisfying witness for the decoded bytes proves about the program, and
`emitted_sound_decode` and `emitted_pan_sound_decode` say it for an arbitrary satisfying public
assignment, read through the port cells of the `.ports` file.

The checks left in the builders guard the hypotheses: the loop bound and memory shape of the
recognised state, `wfB` (which decides `WF`), the row bound `2 ^ 24`, `Dcbor.WF` of the encoded
descriptor (the hypothesis of `decodeDescriptorBytes_encodeDescriptorBytes`), the decidable parts
of `PanReady`, and that the run ends normally (or returns a single word). Schema validation and
the agreement of the unrolled semantics with the evaluator are theorems here and are not checked.
The comparisons with the vector's expected result and final state test the evaluator port, and
the size bound is the Rust loader's. -/

namespace PanZk.Compile

open PanZk.Pancake
open PanZk.Pancake.Compile (localisedProg progEvents progEids)
open Dsig.Ir
open Dsig.Emit
open Dsig.Compiler.RegionDescriptor
open Dsig.Compiler.PanCatenaWeld (Region)

set_option autoImplicit false

/-- The Rust loader's bound on descriptor bytes. -/
def maxDescriptorBytes : Nat := 1 <<< 20

def renderColumn (name : String) (values : List Nat) : String :=
  values.foldl (fun acc v => acc ++ " " ++ toString v) name

structure Artifact where
  name : String
  cbor : ByteArray
  pin : String
  witness : String
  ports : String
  /-- The gate rows of table `w`. -/
  gates : Nat
  /-- The rows of table `w`, a power of two. -/
  rows : Nat

/-- The witness file of a region run on `ins` to `outs`. The first line is
`rows R gates G ports N`: table `w` has `R` rows, of which the first `G` hold gates, and there
are `N` input and `N` output port words. Then one line `public w <column> v…` for each public
column `regionStatement` is defined from (`publicColumns`), and one line
`committed <table> <column> v…` for each committed column `regionWitness` is defined from
(`regionWitnessColumns`), every value in row order. -/
def witnessText {n : Nat} (region : Region n n) (ins outs : Fin n → Nat) : String :=
  String.intercalate "\n"
    ([s!"rows {regionRows region} gates {(regionGatesW region).length} ports {n}"] ++
      (publicColumns region ins outs).map (fun c => renderColumn s!"public w {c.1}" c.2) ++
      (regionWitnessColumns region ins).map
        (fun c => renderColumn s!"committed {c.1} {c.2.1}" c.2.2)) ++ "\n"

/-- One line of the port map: direction, word index, what it is, then table, column and row of
each of its cells, the low half first. -/
def portLine (portName : Nat → String) (dir : String) (i : Nat)
    (cells : List (String × String × Nat)) : String :=
  s!"{dir} {i} {portName i} " ++
    String.intercalate " " (cells.map (fun c => s!"{c.1} {c.2.1} {c.2.2}"))

/-- The port map file: a line for each input word with its `regionInputCells`, then a line for
each output word with its `regionOutputCells` (`portsText_eq`). `statementOf_input` and
`statementOf_output` prove the statement holds the halves of each word there. The gate count
the output rows are computed from is computed once. -/
def portsText {n : Nat} (region : Region n n) (portName : Nat → String) : String :=
  let len := (regionGatesW region).length
  String.intercalate "\n"
    ((List.finRange n).map (fun i => portLine portName "in" i.val [("w", "plo", i.val), ("w", "phi", i.val)]) ++
      (List.finRange n).map (fun j =>
        portLine portName "out" j.val [("w", "plo", len - n + j.val), ("w", "phi", len - n + j.val)])) ++
    "\n"

theorem portsText_eq {n : Nat} (region : Region n n) (portName : Nat → String) :
    portsText region portName = String.intercalate "\n"
      ((List.finRange n).map (fun i => portLine portName "in" i.val (regionInputCells region i)) ++
        (List.finRange n).map (fun j =>
          portLine portName "out" j.val (regionOutputCells region j))) ++ "\n" :=
  rfl

/-- Descriptor, pin, witness and port map for a word region run on `ins` to `outs`. `portName`
names port word `i`. The callers prove the schema validity of the descriptor (`compile_valid`,
`pan_valid`) from the row bound checked here. -/
def regionArtifact {n : Nat} (name : String) (region : Region n n) (ins outs : Fin n → Nat)
    (portName : Nat → String) : Except String Artifact := do
  let cost := regionCost region
  if cost > 2 ^ 24 then throw s!"the program needs up to {cost} rows, over 2^24"
  let desc := compileRegion region
  -- The hypothesis of `decodeDescriptorBytes_encodeDescriptorBytes`.
  unless Dcbor.WF (encodeDescriptor desc) do throw "descriptor is not canonical CBOR"
  let (cbor, pin) := descriptorCborBytesAndPin desc
  if cbor.size > maxDescriptorBytes then
    throw s!"descriptor has {cbor.size} bytes, over the loader's {maxDescriptorBytes}"
  return { name, cbor, pin, witness := witnessText region ins outs,
           ports := portsText region portName, gates := (regionGatesW region).length,
           rows := regionRows region }

/-- Read a `crep-eval` vector as a fragment statement and state, with every loop bounded by the
initial clock, and check that its evaluation agrees with the vector and ends normally. -/
def crepFront (prog : Crep.Prog) (initial : CrepState) (expectedResult : Option CrepResult)
    (expectedFinal : CrepState) : Except String (FStmt × Word × MSt) := do
  let some p := FStmt.ofCrep initial.clock prog | throw "program is outside the compiled fragment"
  let some (base, sIn) := MSt.ofCrep initial | throw "initial state is outside the compiled fragment"
  unless p.wfB (layoutOf base sIn) do
    throw "program uses an undeclared variable or a shift of 64 or more"
  let (result, final) ← Crep.evaluate prog initial
  unless renderedCrepResult result == renderedCrepResult expectedResult do
    throw "evaluation result differs from the vector"
  unless Sexp.render (encodeCrepState final) == Sexp.render (encodeCrepState expectedFinal) do
    throw "final state differs from the vector"
  unless result.isNone do
    throw s!"evaluation ends with {renderedCrepResult result}: there is no statement to prove"
  return (p, base, sIn)

def buildArtifact (name : String) (prog : Crep.Prog) (initial : CrepState)
    (expectedResult : Option CrepResult) (expectedFinal : CrepState) :
    Except String Artifact := do
  let (p, base, sIn) ← crepFront prog initial expectedResult expectedFinal
  let L := layoutOf base sIn
  let sOut := mexec L p true (accepted sIn)
  regionArtifact name (fragRegion L p) (inputWords L sIn) (encode L (accepted sOut)) (portName L)

/-- Port names of an entry region: the state ports, then the returned word and its flags. -/
def portNameP (L : Layout) (i : Nat) : String :=
  if i < nPorts L then portName L i
  else match i - nPorts L with
    | 0 => "ret"
    | 1 => "rv"
    | 2 => "brk"
    | _ => "cnt"

/-- The layout of an entry body run on the memory of `m`. -/
def panLayout (body : Proc.Stmt) (base : Word) (m : MSt) : Layout :=
  ⟨body.slots, m.mem.length, base⟩

/-- The input state of an entry body: every variable slot `0`, the memory, clock and flag of
`m`, and no completion pending. -/
def panInput (body : Proc.Stmt) (m : MSt) : Proc.St :=
  ⟨{ m with vars := List.replicate body.slots 0 }, false, 0, false, false⟩

/-- Decides `PanReady.eshapes`: the exception names of the state and of the program agree. -/
def eshapesB (code : List (Name × Pan.Function)) (s : PanState) : Bool :=
  s.eshapes.all (fun e => (lookup e.1 (progEids code)).isSome) &&
    (progEids code).all (fun e => (lookup e.1 s.eshapes).isSome)

/-- Read a `pan-eval` vector `Call none f []` on a parameterless `f` as an entry body and a
memory state, check the decidable hypotheses of `pan_sound` and `pan_complete`, and check that
the panLang run agrees with the vector and returns a single word. -/
def panFront (prog : Pan.Prog) (initial : PanState) (expectedResult : Option PanResult)
    (expectedFinal : PanState) : Except String (Proc.Stmt × Word × MSt) := do
  let .Call none start [] := prog | throw "not a call of a parameterless entry function"
  unless initial.locals.isEmpty do throw "the entry call must start with no locals"
  unless initial.code.all (fun item => localisedProg item.2.body) do
    throw "a function body names a global variable"
  unless decide ((progEvents initial.code).length < 2 ^ 64) do
    throw "the program has 2^64 or more exception names"
  unless eshapesB initial.code initial do
    throw "the state's exception shapes do not name exactly the program's exceptions"
  let some body := Proc.panEntry initial.code start initial.clock
    | throw "entry function is not parameterless or is outside the compiled fragment"
  let some (base, m) := MSt.ofCrep (Proc.crepOf initial initial.code)
    | throw "memory is not word cells at consecutive word addresses, or the clock is not a word"
  let L := panLayout body base m
  unless body.wfB L [] do throw "body reads an undeclared slot or shifts by 64 or more"
  let (result, final) ← Pan.evaluate prog initial
  unless renderedPanResult result == renderedPanResult expectedResult do
    throw "evaluation result differs from the vector"
  unless Sexp.render (encodePanState final) == Sexp.render (encodePanState expectedFinal) do
    throw "final state differs from the vector"
  let some (.Return v) := result
    | throw s!"panLang ends with {renderedPanResult result}: there is no statement to prove"
  let sOut := Proc.execEntry L body (panInput body m)
  unless decide ((Pan.flatten v).head? = some (.Word sOut.rv)) do
    throw "the entry function returns a value that is not a single word"
  return (body, base, m)

/-- A `pan-eval` vector: the statement `pan_sound` and `pan_complete` are about. The output
state is `execEntry` of the input state. -/
def buildPanArtifact (name : String) (prog : Pan.Prog) (initial : PanState)
    (expectedResult : Option PanResult) (expectedFinal : PanState) : Except String Artifact := do
  let (body, base, m) ← panFront prog initial expectedResult expectedFinal
  let L := panLayout body base m
  let sIn := panInput body m
  let sOut := Proc.execEntry L body sIn
  regionArtifact name (Proc.entryRegion L body) (Proc.encodeP L sIn) (Proc.encodeP L sOut)
    (portNameP L)


/-! ## What the artifacts are -/

theorem regionArtifact_spec {n : Nat} {name : String} {region : Region n n} {ins outs : Fin n → Nat}
    {portName : Nat → String} {a : Artifact}
    (h : regionArtifact name region ins outs portName = .ok a) :
    regionCost region ≤ 2 ^ 24 ∧ Dcbor.WF (encodeDescriptor (compileRegion region)) = true ∧
      a.cbor.data.toList = encodeDescriptorBytes (compileRegion region) ∧
      a.cbor.size ≤ maxDescriptorBytes ∧ a.pin = descriptorPin (compileRegion region) ∧
      a.witness = witnessText region ins outs ∧ a.ports = portsText region portName ∧
      a.name = name := by
  unfold regionArtifact at h
  by_cases hc : regionCost region > 2 ^ 24
  · simp [hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  by_cases hw : Dcbor.WF (encodeDescriptor (compileRegion region)) = true
  · simp only [hc, hw, ite_false, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    simp only [ite_true] at h
    split at h
    · cases h
    rename_i hsize
    simp only [Except.ok.injEq] at h
    subst h
    refine ⟨Nat.le_of_not_gt hc, hw, ?_, Nat.le_of_not_gt hsize, rfl, rfl, rfl, rfl⟩
    simp [descriptorCborBytesAndPin]
  · simp [hc, hw, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

theorem crepFront_spec {prog : Crep.Prog} {initial : CrepState} {er : Option CrepResult}
    {ef : CrepState} {p : FStmt} {base : Word} {sIn : MSt}
    (h : crepFront prog initial er ef = .ok (p, base, sIn)) :
    FStmt.ofCrep initial.clock prog = some p ∧ MSt.ofCrep initial = some (base, sIn) ∧
      p.WF (layoutOf base sIn) ∧ ∃ final, Crep.evaluate prog initial = .ok (none, final) := by
  unfold crepFront at h
  cases hp : FStmt.ofCrep initial.clock prog with
  | none => simp [hp] at h
  | some p' =>
    cases hs : MSt.ofCrep initial with
    | none => simp [hp, hs] at h
    | some bs =>
      obtain ⟨base', sIn'⟩ := bs
      simp only [hp, hs] at h
      by_cases hw : FStmt.wfB (layoutOf base' sIn') p' = true
      · cases he : Crep.evaluate prog initial with
        | error e => simp [hw, he, bind, Except.bind] at h
        | ok rf =>
          obtain ⟨r, f⟩ := rf
          simp only [hw, he, ite_true, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw] at h
          split at h
          · split at h
            · split at h
              · rename_i hn
                simp only [Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                cases r with
                | none => exact ⟨rfl, rfl, (FStmt.wfB_iff _ _).1 hw, f, rfl⟩
                | some _ => simp at hn
              · cases h
            · cases h
          · cases h
      · simp [hw, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

theorem MSt.ofCrep_facts {cs : CrepState} {base : Word} {s : MSt}
    (h : MSt.ofCrep cs = some (base, s)) :
    cs.memaddrs = addrsFrom base s.mem.length ∧ cs.memory = memFrom base s.mem ∧
      cs.clock < 2 ^ 64 ∧ s.clock = BitVec.ofNat 64 cs.clock ∧ s.ok = true := by
  unfold MSt.ofCrep at h
  simp only at h
  split at h
  · rename_i hc
    obtain ⟨_, h2, h3, h4⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨h2, h3, h4, rfl, rfl⟩
  · cases h

/-- The statement of a run is the public columns the witness file prints, read row by row. -/
theorem statementOf_eq (L : Layout) (p : FStmt) (sIn sOut : MSt) :
    statementOf L p sIn sOut = fun _ col row =>
      match (publicColumns (fragRegion L p) (inputWords L sIn) (encode L (accepted sOut))).lookup col with
      | some l => Dsig.Piop.Fp61.ofNat (l.getD row 0)
      | none => Dsig.Piop.Fp61.ofNat 0 :=
  rfl

/-- The statement of an entry run is the public columns the witness file prints. -/
theorem panStatement_eq (L : Layout) (body : Proc.Stmt) (sIn sOut : Proc.St) :
    Proc.panStatement L body sIn sOut = fun _ col row =>
      match (publicColumns (Proc.entryRegion L body) (Proc.encodeP L sIn)
          (Proc.encodeP L sOut)).lookup col with
      | some l => Dsig.Piop.Fp61.ofNat (l.getD row 0)
      | none => Dsig.Piop.Fp61.ofNat 0 :=
  rfl

theorem buildArtifact_spec {name : String} {prog : Crep.Prog} {initial : CrepState}
    {er : Option CrepResult} {ef : CrepState} {a : Artifact}
    (h : buildArtifact name prog initial er ef = .ok a) :
    ∃ (p : FStmt) (base : Word) (sIn sOut : MSt) (L : Layout),
      FStmt.ofCrep initial.clock prog = some p ∧ MSt.ofCrep initial = some (base, sIn) ∧
      L = layoutOf base sIn ∧ sOut = mexec L p true (accepted sIn) ∧
      p.WF L ∧ p.BoundsWord ∧ p.Fits sIn.clock.toNat ∧ sIn.Shaped L ∧ sOut.Shaped L ∧
      compileCost L p ≤ 2 ^ 24 ∧ validateDescriptor (compileDescriptor L p) = .ok () ∧
      a.cbor.data.toList = encodeDescriptorBytes (compileDescriptor L p) ∧
      decodeDescriptorBytes a.cbor.data.toList = some (compileDescriptor L p) ∧
      a.cbor.size ≤ maxDescriptorBytes ∧ a.pin = descriptorPin (compileDescriptor L p) ∧
      Crep.evaluate prog initial = .ok (none, sOut.toCrep initial base) ∧
      Sat (compileDescriptor L p) (statementOf L p sIn sOut)
        (regionWitness (fragRegion L p) (inputWords L sIn)) ∧
      a.witness = witnessText (fragRegion L p) (inputWords L sIn) (encode L (accepted sOut)) ∧
      a.ports = portsText (fragRegion L p) (portName L) ∧ a.name = name := by
  unfold buildArtifact at h
  cases hf : crepFront prog initial er ef with
  | error e => simp [hf, bind, Except.bind] at h
  | ok x =>
    obtain ⟨p, base, sIn⟩ := x
    simp only [hf, bind, Except.bind] at h
    obtain ⟨hp, hs, hwf, final, hev⟩ := crepFront_spec hf
    obtain ⟨hcost, hcbor, hbytes, hsize, hpin, hwit, hports, hname⟩ := regionArtifact_spec h
    obtain ⟨-, -, hclk, hclock, hok⟩ := MSt.ofCrep_facts hs
    have hclk' : sIn.clock.toNat = initial.clock := by
      rw [hclock, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hclk]
    have hb : p.BoundsWord := FStmt.boundsWord_ofCrep hclk hp
    have hfits : p.Fits sIn.clock.toNat := FStmt.fits_ofCrep (Nat.le_of_eq hclk') hp
    have hin : (accepted sIn).Shaped (layoutOf base sIn) := ⟨rfl, rfl⟩
    have hev' : Crep.evaluate p.toCrep ((accepted sIn).toCrep initial (layoutOf base sIn).base) =
        .ok (none, final) := by
      rw [FStmt.toCrep_ofCrep _ prog p hp]
      exact (MSt.toCrep_ofCrep hs).symm ▸ hev
    have hokOut := mexec_complete (layoutOf base sIn) initial p (accepted sIn) hwf hin rfl hfits
      final hev'
    have hsound := mexec_sound (layoutOf base sIn) initial p (accepted sIn) hwf hin hokOut
    rw [FStmt.toCrep_ofCrep _ prog p hp] at hsound
    have hacc : accepted (mexec (layoutOf base sIn) p true (accepted sIn)) =
        mexec (layoutOf base sIn) p true (accepted sIn) := by
      cases hmx : mexec (layoutOf base sIn) p true (accepted sIn) with
      | mk vars mem clock ok =>
        have : ok = true := by simpa [hmx] using hokOut
        simp [accepted, this]
    have hsat : Sat (compileDescriptor (layoutOf base sIn) p)
        (statementOf (layoutOf base sIn) p sIn (mexec (layoutOf base sIn) p true (accepted sIn)))
        (regionWitness (fragRegion (layoutOf base sIn) p) (inputWords (layoutOf base sIn) sIn)) := by
      have hc := compileRegion_complete (fragRegion (layoutOf base sIn) p)
        (fragRegion_isWord _ p hwf hb) hcost (inputWords (layoutOf base sIn) sIn) (encode_lt _ _)
      rw [inputWords, fragRegion_eval _ p (accepted sIn) hin hwf hb] at hc
      simpa [statementOf, inputWords, compileDescriptor, hacc] using hc
    refine ⟨p, base, sIn, _, (layoutOf base sIn), hp, hs, rfl, rfl, hwf, hb, hfits, ⟨rfl, rfl⟩,
      mexec_shaped _ p true _ hin, hcost, compile_valid _ p hwf hb hcost, hbytes, ?_, hsize, hpin,
      ?_, hsat, hwit, hports, hname⟩
    · rw [hbytes]; exact decodeDescriptorBytes_encodeDescriptorBytes _ hcbor
    · change Crep.evaluate prog (sIn.toCrep initial base) = _ at hsound
      rwa [MSt.toCrep_ofCrep hs] at hsound

theorem lookup_isSome {β : Type} (k : Name) :
    ∀ l : List (Name × β), (lookup k l).isSome = true ↔ ∃ x ∈ l, x.1 = k
  | [] => by simp [lookup]
  | (k', v) :: rest => by
    by_cases hk : k = k'
    · subst hk; simp [lookup]
    · have hb : (k == k') = false := by simpa using hk
      simp only [lookup, hb, Bool.false_eq_true, ite_false, lookup_isSome k rest, List.mem_cons]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, Or.inr hx, rfl⟩
      · rintro ⟨x, hx | hx, rfl⟩
        · subst hx; exact absurd rfl hk
        · exact ⟨x, hx, rfl⟩

theorem eshapesB_spec {code : List (Name × Pan.Function)} {s : PanState}
    (h : eshapesB code s = true) :
    ∀ e, (lookup e s.eshapes).isSome ↔ (lookup e (progEids code)).isSome := by
  simp only [eshapesB, Bool.and_eq_true, List.all_eq_true] at h
  intro e
  rw [lookup_isSome, lookup_isSome]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (lookup_isSome _ _).1 (h.1 x hx)
  · rintro ⟨x, hx, rfl⟩; exact (lookup_isSome _ _).1 (h.2 x hx)

theorem panFront_spec {prog : Pan.Prog} {initial : PanState} {er : Option PanResult}
    {ef : PanState} {body : Proc.Stmt} {base : Word} {m : MSt}
    (h : panFront prog initial er ef = .ok (body, base, m)) :
    ∃ (start : Name) (v : Pan.Value) (final : PanState),
      prog = .Call none start [] ∧ Proc.PanReady initial.code initial ∧
      Proc.panEntry initial.code start initial.clock = some body ∧
      MSt.ofCrep (Proc.crepOf initial initial.code) = some (base, m) ∧
      body.WF (panLayout body base m) [] ∧
      Pan.evaluate prog initial = .ok (some (.Return v), final) ∧
      (Pan.flatten v).head? =
        some (.Word (Proc.execEntry (panLayout body base m) body (panInput body m)).rv) := by
  unfold panFront at h
  split at h
  · rename_i start
    by_cases h1 : initial.locals.isEmpty = true
    case neg => simp only [h1, Bool.false_eq_true, ite_false] at h; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [h1, ite_true] at h
    by_cases h2 : (initial.code.all fun item => localisedProg item.snd.body) = true
    case neg => simp only [h2, Bool.false_eq_true, ite_false] at h; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [h2, ite_true] at h
    by_cases h3 : decide ((progEvents initial.code).length < 2 ^ 64) = true
    case neg => simp only [h3, Bool.false_eq_true, ite_false] at h; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [h3, ite_true] at h
    by_cases h4 : eshapesB initial.code initial = true
    case neg => simp only [h4, Bool.false_eq_true, ite_false] at h; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [h4, ite_true] at h
    cases he : Proc.panEntry initial.code start initial.clock with
    | none => simp [he, throw, throwThe, MonadExceptOf.throw] at h
    | some body' =>
    cases hs : MSt.ofCrep (Proc.crepOf initial initial.code) with
    | none => simp [he, hs, throw, throwThe, MonadExceptOf.throw] at h
    | some bm =>
    obtain ⟨base', m'⟩ := bm
    simp only [he, hs] at h
    by_cases hw : Proc.Stmt.wfB (panLayout body' base' m') [] body' = true
    case neg => simp [hw, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [hw, ite_true] at h
    cases hev : Pan.evaluate (Pan.Prog.Call none start []) initial with
    | error e => simp [hev, bind, Except.bind] at h
    | ok rf =>
    obtain ⟨r, f⟩ := rf
    simp only [hev, bind, Except.bind] at h
    by_cases h5 : (renderedPanResult r == renderedPanResult er) = true
    case neg => simp only [h5, Bool.false_eq_true, ite_false] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
    simp only [h5, ite_true] at h
    by_cases h6 : ((encodePanState f).render == (encodePanState ef).render) = true
    case neg => simp only [h6, Bool.false_eq_true, ite_false] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
    simp only [h6, ite_true] at h
    split at h
    · rename_i v
      by_cases h7 : decide ((Pan.flatten v).head? =
          some (WordLab.Word (Proc.execEntry (panLayout body' base' m') body' (panInput body' m')).rv)) = true
      case neg => simp only [h7, Bool.false_eq_true, ite_false] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
      simp only [h7, ite_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨start, v, f, rfl, ⟨rfl, by simpa using h1, by simpa using h2, by simpa using h3,
        eshapesB_spec h4⟩, he, rfl, (Proc.Stmt.wfB_iff _ _ _).1 hw, rfl, of_decide_eq_true h7⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem buildPanArtifact_spec {name : String} {prog : Pan.Prog} {initial : PanState}
    {er : Option PanResult} {ef : PanState} {a : Artifact}
    (h : buildPanArtifact name prog initial er ef = .ok a) :
    ∃ (start : Name) (body : Proc.Stmt) (base : Word) (m : MSt) (L : Layout) (sIn sOut : Proc.St),
      prog = .Call none start [] ∧ initial.clock < 2 ^ 64 ∧
      Proc.panEntry initial.code start initial.clock = some body ∧
      MSt.ofCrep (Proc.crepOf initial initial.code) = some (base, m) ∧
      L = panLayout body base m ∧ sIn = panInput body m ∧ sOut = Proc.execEntry L body sIn ∧
      Proc.PanReady initial.code initial ∧ Proc.Holds L sIn initial ∧
      body.WF L [] ∧ body.BoundsWord ∧ sIn.m.clock.toNat = initial.clock ∧
      body.Fits sIn.m.clock.toNat ∧
      sIn.m.Shaped L ∧ sIn.run = true ∧ sIn.m.ok = true ∧ sOut.m.Shaped L ∧ sOut.m.ok = true ∧
      regionCost (Proc.entryRegion L body) ≤ 2 ^ 24 ∧
      validateDescriptor (Proc.panDescriptor L body) = .ok () ∧
      a.cbor.data.toList = encodeDescriptorBytes (Proc.panDescriptor L body) ∧
      decodeDescriptorBytes a.cbor.data.toList = some (Proc.panDescriptor L body) ∧
      a.cbor.size ≤ maxDescriptorBytes ∧ a.pin = descriptorPin (Proc.panDescriptor L body) ∧
      (∃ (v : Pan.Value) (final : PanState),
        Pan.evaluate prog initial = .ok (some (.Return v), final) ∧
        (Pan.flatten v).head? = some (.Word sOut.rv) ∧
        final.memaddrs = addrsFrom base sOut.m.mem.length ∧
        final.memory = memFrom base sOut.m.mem ∧ final.clock = sOut.m.clock.toNat) ∧
      Sat (Proc.panDescriptor L body) (Proc.panStatement L body sIn sOut)
        (regionWitness (Proc.entryRegion L body) (Proc.encodeP L sIn)) ∧
      a.witness = witnessText (Proc.entryRegion L body) (Proc.encodeP L sIn) (Proc.encodeP L sOut) ∧
      a.ports = portsText (Proc.entryRegion L body) (portNameP L) ∧ a.name = name := by
  unfold buildPanArtifact at h
  cases hf : panFront prog initial er ef with
  | error e => simp [hf, bind, Except.bind] at h
  | ok x =>
    obtain ⟨body, base, m⟩ := x
    simp only [hf, bind, Except.bind] at h
    obtain ⟨start, v, final, rfl, hready, he, hs, hwf, hev, hrv⟩ := panFront_spec hf
    obtain ⟨hcost, hcbor, hbytes, hsize, hpin, hwit, hports, hname⟩ := regionArtifact_spec h
    obtain ⟨hma, hmem, hclk, hclock, hok⟩ := MSt.ofCrep_facts hs
    have hclk' : (panInput body m).m.clock.toNat = initial.clock := by
      show m.clock.toNat = _
      rw [hclock, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hclk]
      rfl
    have hb : body.BoundsWord := Proc.panEntry_boundsWord he hclk
    have hfits : body.Fits (panInput body m).m.clock.toNat := Proc.panEntry_fits he (Nat.le_of_eq hclk')
    have hin : (panInput body m).m.Shaped (panLayout body base m) := by
      simp [panInput, panLayout, MSt.Shaped]
    have hholds : Proc.Holds (panLayout body base m) (panInput body m) initial :=
      ⟨hma, hmem, hclk'.symm⟩
    obtain ⟨sOut', hout', hok', hsat', _, hfinal⟩ := Proc.pan_complete initial.code start
      initial.clock body he hclk (panLayout body base m) hwf hcost (panInput body m) hin rfl hok
      (Nat.le_of_eq hclk') initial hready hholds v final hev
    have hreg := compileRegion_sound (Proc.entryRegion (panLayout body base m) body)
      (Proc.entryRegion_isWord _ body hwf hb) hcost _ (Proc.encodeP_lt _ _) _ (Proc.encodeP_lt _ _)
      _ hsat'
    rw [Proc.entryRegion_eval _ body _ hin hwf hb] at hreg
    have heq := Proc.encodeP_inj hout' (Proc.execEntry_shaped _ body _ hin) hreg
    subst heq
    refine ⟨start, body, base, m, _, _, _, rfl, hclk, he, hs, rfl, rfl, rfl, hready, hholds, hwf, hb,
      hclk', hfits, hin, rfl, hok, hout', hok', hcost, Proc.pan_valid _ body hwf hb hcost, hbytes,
      ?_, hsize, hpin, ⟨v, final, hev, hrv, hfinal⟩, hsat', hwit, hports, hname⟩
    rw [hbytes]; exact decodeDescriptorBytes_encodeDescriptorBytes _ hcbor

/-- **What an emitted crepLang artifact proves.** The bytes `panzk-emit` writes for a
`crep-eval` vector decode to the descriptor of the program read from the vector, and a
satisfying witness for it, with the vector's initial state as public input and any state
`sOut` as public output, exists only if the program evaluates from the initial state to `sOut`
and ends normally. -/
theorem emitted_sound {name : String} {prog : Crep.Prog} {initial : CrepState}
    {er : Option CrepResult} {ef : CrepState} {a : Artifact}
    (h : buildArtifact name prog initial er ef = .ok a) {d : CanonicalDescriptor}
    (hd : decodeDescriptorBytes a.cbor.data.toList = some d) :
    ∃ (p : FStmt) (base : Word) (sIn : MSt),
      FStmt.ofCrep initial.clock prog = some p ∧ MSt.ofCrep initial = some (base, sIn) ∧
      d = compileDescriptor (layoutOf base sIn) p ∧
      ∀ (sOut : MSt) (wit : TableAssignment), sOut.Shaped (layoutOf base sIn) →
        Sat d (statementOf (layoutOf base sIn) p sIn sOut) wit →
        Crep.evaluate prog initial = .ok (none, sOut.toCrep initial base) := by
  obtain ⟨p, base, sIn, _, _, hp, hs, rfl, -, hwf, hb, -, -, -, hcost, -, -, hdec, -⟩ :=
    buildArtifact_spec h
  rw [hdec] at hd
  cases hd
  exact ⟨p, base, sIn, hp, hs, rfl, fun sOut wit hout hsat =>
    recognized_sound prog initial _ p base sIn sOut hp hs hwf hb hout hcost wit hsat⟩

/-- **What an emitted panLang artifact proves.** The bytes `panzk-emit` writes for a `pan-eval`
vector decode to the descriptor of the entry body read from the vector, and a satisfying witness
for it, with the vector's input state as public input and any state `sOut` with `ok` set as
public output, exists only if every panLang run of the entry call from a ready state holding the
input memory and clock that does not fail returns, with `sOut`'s returned word (or a value that
is not one word, and `sOut.rv = 0`), memory and clock. -/
theorem emitted_pan_sound {name : String} {prog : Pan.Prog} {initial : PanState}
    {er : Option PanResult} {ef : PanState} {a : Artifact}
    (h : buildPanArtifact name prog initial er ef = .ok a) {d : CanonicalDescriptor}
    (hd : decodeDescriptorBytes a.cbor.data.toList = some d) :
    ∃ (start : Name) (body : Proc.Stmt) (base : Word) (m : MSt) (L : Layout) (sIn : Proc.St),
      prog = .Call none start [] ∧ Proc.panEntry initial.code start initial.clock = some body ∧
      MSt.ofCrep (Proc.crepOf initial initial.code) = some (base, m) ∧
      L = panLayout body base m ∧ sIn = panInput body m ∧ d = Proc.panDescriptor L body ∧
      Proc.PanReady initial.code initial ∧ Proc.Holds L sIn initial ∧
      ∀ (sOut : Proc.St) (wit : TableAssignment), sOut.m.Shaped L → sOut.m.ok = true →
        Sat d (Proc.panStatement L body sIn sOut) wit →
        ∀ (s : PanState), Proc.PanReady initial.code s → Proc.Holds L sIn s →
        ∀ (res : Option PanResult) (s1 : PanState), Pan.evaluate prog s = .ok (res, s1) →
          res ≠ some .Error →
          ∃ v, res = some (.Return v) ∧
            ((Pan.flatten v).head? = some (.Word sOut.rv) ∨
              (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ sOut.rv = 0)) ∧
            s1.memaddrs = addrsFrom L.base sOut.m.mem.length ∧
            s1.memory = memFrom L.base sOut.m.mem ∧ s1.clock = sOut.m.clock.toNat := by
  obtain ⟨start, body, base, m, L, sIn, _, rfl, hclk, he, hs, hL, hsIn, -, hready, hholds, hwf, -,
    -, -, hin, hrun, -, -, -, hcost, -, -, hdec, -⟩ := buildPanArtifact_spec h
  rw [hdec] at hd
  cases hd
  refine ⟨start, body, base, m, L, sIn, rfl, he, hs, hL, hsIn, rfl, hready, hholds, ?_⟩
  intro sOut wit hout hok hsat s hready' hholds' res s1 hev hres
  exact Proc.pan_sound initial.code start initial.clock body he hclk L hwf hcost sIn sOut hin hrun
    hout hok wit hsat s hready' hholds' res s1 hev hres

/-- **What an emitted crepLang artifact proves, read through the port map.** For every public
assignment `pub` that some witness makes satisfy the decoded descriptor, the output words at the
output cells are the unrolled run of the program on the input words at the input cells: when those
are the words of a state `s`, the outputs are the words of `mexec` from `s`, and if its flag is set
crepLang evaluates the program from `s` to that state normally. No other assumption on `pub` is
needed; in particular the port cells need not be known to hold 32-bit halves. -/
theorem emitted_sound_decode {name : String} {prog : Crep.Prog} {initial : CrepState}
    {er : Option CrepResult} {ef : CrepState} {a : Artifact}
    (h : buildArtifact name prog initial er ef = .ok a) {d : CanonicalDescriptor}
    (hd : decodeDescriptorBytes a.cbor.data.toList = some d) :
    ∃ (p : FStmt) (base : Word) (sIn : MSt),
      FStmt.ofCrep initial.clock prog = some p ∧ MSt.ofCrep initial = some (base, sIn) ∧
      d = compileDescriptor (layoutOf base sIn) p ∧
      ∀ (pub wit : TableAssignment), Sat d pub wit →
        decodeOutputs (fragRegion (layoutOf base sIn) p) pub =
          (fragRegion (layoutOf base sIn) p).eval (decodeInputs (fragRegion (layoutOf base sIn) p) pub) ∧
        ∀ s : MSt, s.Shaped (layoutOf base sIn) →
          decodeInputs (fragRegion (layoutOf base sIn) p) pub = encode (layoutOf base sIn) s →
          decodeOutputs (fragRegion (layoutOf base sIn) p) pub =
              encode (layoutOf base sIn) (mexec (layoutOf base sIn) p true s) ∧
            ((mexec (layoutOf base sIn) p true s).ok = true →
              Crep.evaluate prog (s.toCrep initial base) =
                .ok (none, (mexec (layoutOf base sIn) p true s).toCrep initial base)) := by
  obtain ⟨p, base, sIn, _, _, hp, hs, rfl, -, hwf, hb, -, -, -, hcost, -, -, hdec, -⟩ :=
    buildArtifact_spec h
  rw [hdec] at hd
  cases hd
  refine ⟨p, base, sIn, hp, hs, rfl, fun pub wit hsat => ?_⟩
  have hdecode := compileRegion_sound_decode (fragRegion (layoutOf base sIn) p)
    (fragRegion_isWord _ p hwf hb) hcost pub wit hsat
  refine ⟨hdecode, fun s hsh hin => ⟨?_, fun hok => ?_⟩⟩
  · rw [hdecode, hin, fragRegion_eval _ p s hsh hwf hb]
  · have e := mexec_sound (layoutOf base sIn) initial p s hwf hsh hok
    rwa [FStmt.toCrep_ofCrep _ prog p hp] at e

/-- **What an emitted panLang artifact proves, read through the port map.** For every public
assignment that some witness makes satisfy the decoded descriptor, the output words at the output
cells are the entry region's value on the input words at the input cells; when those are the words
of a running state `s`, the outputs are the words of `execEntry` from `s`, and if its flag is set
every panLang run of the entry call from a ready state holding `s` that does not fail returns
with that state's returned word, memory and clock. -/
theorem emitted_pan_sound_decode {name : String} {prog : Pan.Prog} {initial : PanState}
    {er : Option PanResult} {ef : PanState} {a : Artifact}
    (h : buildPanArtifact name prog initial er ef = .ok a) {d : CanonicalDescriptor}
    (hd : decodeDescriptorBytes a.cbor.data.toList = some d) :
    ∃ (start : Name) (body : Proc.Stmt) (base : Word) (m : MSt) (L : Layout),
      prog = .Call none start [] ∧ Proc.panEntry initial.code start initial.clock = some body ∧
      MSt.ofCrep (Proc.crepOf initial initial.code) = some (base, m) ∧
      L = panLayout body base m ∧ d = Proc.panDescriptor L body ∧
      ∀ (pub wit : TableAssignment), Sat d pub wit →
        decodeOutputs (Proc.entryRegion L body) pub =
          (Proc.entryRegion L body).eval (decodeInputs (Proc.entryRegion L body) pub) ∧
        ∀ s : Proc.St, s.m.Shaped L → s.run = true →
          decodeInputs (Proc.entryRegion L body) pub = Proc.encodeP L s →
          decodeOutputs (Proc.entryRegion L body) pub = Proc.encodeP L (Proc.execEntry L body s) ∧
            ((Proc.execEntry L body s).m.ok = true →
              ∀ (ps : PanState), Proc.PanReady initial.code ps → Proc.Holds L s ps →
              ∀ (res : Option PanResult) (s1 : PanState), Pan.evaluate prog ps = .ok (res, s1) →
                res ≠ some .Error →
                ∃ v, res = some (.Return v) ∧
                  ((Pan.flatten v).head? = some (.Word (Proc.execEntry L body s).rv) ∨
                    (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ (Proc.execEntry L body s).rv = 0)) ∧
                  s1.memaddrs = addrsFrom L.base (Proc.execEntry L body s).m.mem.length ∧
                  s1.memory = memFrom L.base (Proc.execEntry L body s).m.mem ∧
                  s1.clock = (Proc.execEntry L body s).m.clock.toNat) := by
  obtain ⟨start, body, base, m, L, -, -, rfl, hclk, he, hs, hL, -, -, -, -, hwf, hb,
    -, -, -, -, -, -, -, hcost, -, -, hdec, -⟩ := buildPanArtifact_spec h
  rw [hdec] at hd
  cases hd
  refine ⟨start, body, base, m, L, rfl, he, hs, hL, rfl, fun pub wit hsat => ?_⟩
  have hdecode := compileRegion_sound_decode (Proc.entryRegion L body)
    (Proc.entryRegion_isWord L body hwf hb) hcost pub wit hsat
  refine ⟨hdecode, fun s hsh hrun hin => ⟨?_, fun hok ps hready hholds res s1 hev hres => ?_⟩⟩
  · rw [hdecode, hin, Proc.entryRegion_eval L body s hsh hwf hb]
  · -- The honest witness satisfies the statement `s ↦ execEntry s`, so `pan_sound` applies.
    have hc := compileRegion_complete (Proc.entryRegion L body) (Proc.entryRegion_isWord L body hwf hb)
      hcost (Proc.encodeP L s) (Proc.encodeP_lt L s)
    rw [Proc.entryRegion_eval L body s hsh hwf hb] at hc
    exact Proc.pan_sound initial.code start initial.clock body he hclk L hwf hcost s
      (Proc.execEntry L body s) hsh hrun (Proc.execEntry_shaped L body s hsh) hok _ hc ps hready
      hholds res s1 hev hres

/-! ## Teeth

Two mutated front ends, each accepted on a concrete vector where the real one gives the
hypothesis the mutant loses: `crepFrontPrevClock` reads loops with the bound `clock - 1`, so the
statement no longer fits the initial clock (`p.Fits sIn.clock.toNat` of `buildArtifact_spec`,
the hypothesis `compile_complete` needs), and `crepFrontNoWf` skips the `wfB` check, so it
accepts a program that names an undeclared variable on a branch the run does not take
(`p.WF L`, which every theorem needs). -/

/-- `crepFront` reading every loop with the bound `clock - 1`. -/
def crepFrontPrevClock (prog : Crep.Prog) (initial : CrepState)
    (expectedResult : Option CrepResult) (expectedFinal : CrepState) :
    Except String (FStmt × Word × MSt) := do
  let some p := FStmt.ofCrep (initial.clock - 1) prog | throw "program is outside the compiled fragment"
  let some (base, sIn) := MSt.ofCrep initial | throw "initial state is outside the compiled fragment"
  unless p.wfB (layoutOf base sIn) do
    throw "program uses an undeclared variable or a shift of 64 or more"
  let (result, final) ← Crep.evaluate prog initial
  unless renderedCrepResult result == renderedCrepResult expectedResult do
    throw "evaluation result differs from the vector"
  unless Sexp.render (encodeCrepState final) == Sexp.render (encodeCrepState expectedFinal) do
    throw "final state differs from the vector"
  unless result.isNone do
    throw s!"evaluation ends with {renderedCrepResult result}: there is no statement to prove"
  return (p, base, sIn)

/-- `crepFront` without the `wfB` check. -/
def crepFrontNoWf (prog : Crep.Prog) (initial : CrepState)
    (expectedResult : Option CrepResult) (expectedFinal : CrepState) :
    Except String (FStmt × Word × MSt) := do
  let some p := FStmt.ofCrep initial.clock prog | throw "program is outside the compiled fragment"
  let some (base, sIn) := MSt.ofCrep initial | throw "initial state is outside the compiled fragment"
  let (result, final) ← Crep.evaluate prog initial
  unless renderedCrepResult result == renderedCrepResult expectedResult do
    throw "evaluation result differs from the vector"
  unless Sexp.render (encodeCrepState final) == Sexp.render (encodeCrepState expectedFinal) do
    throw "final state differs from the vector"
  unless result.isNone do
    throw s!"evaluation ends with {renderedCrepResult result}: there is no statement to prove"
  return (p, base, sIn)

/-- A crepLang state with no variables and no memory. -/
def toothState (clock : Nat) : CrepState :=
  { locals := [], globals := [], memaddrs := [], memory := [], sh_memaddrs := [], clock,
    be := false, base_addr := 0, top_addr := 0, code := [], ffi := 0, io_events := [] }

/-- `while 0 { }`. -/
def whileZero : Crep.Prog := .While (.Const 0) .Skip

/-- `if 0 { x7 := 0 }`: the branch is not taken, and `x7` is not declared. -/
def deadUndeclared : Crep.Prog := .If (.Const 0) (.Assign 7 (.Const 0)) .Skip

theorem toothState_ofCrep (clock : Nat) (h : clock < 2 ^ 64) :
    MSt.ofCrep (toothState clock) = some (0, ⟨[], [], BitVec.ofNat 64 clock, true⟩) := by
  simp [MSt.ofCrep, toothState, localsFrom, addrsFrom, memFrom, h]

#tooth tooth_prev_clock :
    crepFrontPrevClock whileZero (toothState 1) none (toothState 1) =
        .ok (.while 0 (.const 0) .skip, 0, ⟨[], [], 1, true⟩) ∧
      ¬ (FStmt.while 0 (.const 0) .skip).Fits (BitVec.ofNat 64 1).toNat ∧
      crepFront whileZero (toothState 1) none (toothState 1) =
        .ok (.while 1 (.const 0) .skip, 0, ⟨[], [], 1, true⟩) ∧
      (FStmt.while 1 (.const 0) .skip).Fits (BitVec.ofNat 64 1).toNat := by
  have hev : Crep.evaluate whileZero (toothState 1) = .ok (none, toothState 1) := by
    rw [whileZero, evaluate_while]; rfl
  have hs := toothState_ofCrep 1 (by decide)
  have hp1 : FStmt.ofCrep ((toothState 1).clock - 1) whileZero =
      some (.while 0 (.const 0) .skip) := rfl
  have hp : FStmt.ofCrep (toothState 1).clock whileZero = some (.while 1 (.const 0) .skip) := rfl
  refine ⟨?_, by simp [FStmt.Fits], ?_, by simp [FStmt.Fits]⟩
  · simp only [crepFrontPrevClock, hev, hp1, hs, beq_self_eq_true, ite_true,
      Option.isNone_none, bind, Except.bind, pure, Except.pure]
    rfl
  · simp only [crepFront, hev, hp, hs, beq_self_eq_true, ite_true,
      Option.isNone_none, bind, Except.bind, pure, Except.pure]
    rfl

#tooth tooth_no_wf :
    crepFrontNoWf deadUndeclared (toothState 0) none (toothState 0) =
        .ok (.ite (.const 0) (.assign 7 (.const 0)) .skip, 0, ⟨[], [], 0, true⟩) ∧
      ¬ (FStmt.ite (.const 0) (.assign 7 (.const 0)) .skip).WF (layoutOf 0 ⟨[], [], 0, true⟩) ∧
      ∃ e, crepFront deadUndeclared (toothState 0) none (toothState 0) = .error e := by
  have hev : Crep.evaluate deadUndeclared (toothState 0) = .ok (none, toothState 0) := by
    rw [deadUndeclared, evaluate_if]; exact evaluate_skip _
  have hs := toothState_ofCrep 0 (by decide)
  have hp : FStmt.ofCrep (toothState 0).clock deadUndeclared =
      some (.ite (.const 0) (.assign 7 (.const 0)) .skip) := rfl
  refine ⟨?_, by simp [FStmt.WF, FExp.WF, layoutOf],
    "program uses an undeclared variable or a shift of 64 or more", ?_⟩
  · simp only [crepFrontNoWf, hev, hp, hs, beq_self_eq_true, ite_true,
      Option.isNone_none, bind, Except.bind, pure, Except.pure]
    rfl
  · simp only [crepFront, hp, hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    exact ite_eq_right (by decide)

end PanZk.Compile
