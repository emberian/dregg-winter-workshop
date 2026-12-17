import PanZk.Bushel.Modality
import PanZk.HolMeta.CompilerBridge
import PanZk.Zkvm.WordCompile
import PanZk.Compile.FoldKnown

/-! # `PanZk.Bushel.Translate` — a bushel operation as panLang, a word circuit, and `WPRG` bytes

An `OpSource B` is the word-level form of one operation of the bushel `B`: a panLang program
with an entry function taking the argument words of a call, a memory layout holding the state
and the conservation ports as word cells, and the codecs between `B`'s state, results and
calls and those words. The argument words encode the operation and what the step reads of the
verified call context (`AuthCtx`); the circuit checks the step on those words and does not check
how the context was verified.

`compileBushelOp` runs the verified panLang → crepLang translation, reads the entry function as a
procedure body, lowers it to a 64-bit `WordCircuit` and serialises the circuit as `WPRG` v1
bytes. It is translation validation: the artifact is certified by an `OpCert`, whose one semantic
obligation is `refines` — the unrolled execution of the compiled body on the encoding of
`(c, p, s, o)` is the encoding of `B.step c p s o`. The other obligations are decidable checks.

From an `OpCert`:

* `bushel_wprg_sound`, `bushel_wprg_sound_step`: a word trace satisfying the circuit on the
  encoded inputs has the encoding of `B.step c p s o` on its output ports; if its returned word is
  `1` then the step was accepted and the memory ports hold the new state and deltas.
* `bushel_wprg_complete`: every `(c, p, s, o)` has a satisfying trace.
* `bushel_wprog_bytes_sound`: the same for any circuit decoded from the emitted bytes.
* `bushel_fuel_public`: the clock consumed is the bucket's fuel, on the accepted and on the
  rejected path alike, for every state and operation. The clock is a public output of the
  circuit, and this is what keeps it from depending on the branch taken.
* `bushel_hol_panSem_sound`, `bushel_linked_article_panSem_sound`: upstream
  `HOL4.panSem.evaluate` of the entry call, from a state holding the encoded memory, returns the
  accept word and leaves the encoding of the step's result in memory.
  `bushel_linked_article_panSem_sound` assumes the residual open axioms of the linked articles
  hold in the model (`hRes`); nothing in its statement checks them, so a closure that carries a
  false axiom makes it vacuous. `bushel_closed_article_panSem_sound` is the form with no such
  assumption: it takes the decidable check `linkClosed`, that linking left no open axiom, and a
  closure with any residual axiom fails that check (`linkClosed_false_of_residual`).
* `bushel_wprg_hol_agree`: so the output ports of any satisfying trace are the return word and
  final memory of `HOL4.panSem.evaluate`. -/

namespace PanZk.Bushel

open PanZk.OpenTheory PanZk.HolMeta PanZk.HolMeta.PanSemArticleBridge PanZk.HolMeta.CompilerBridge
open PanZk.Pancake PanZk.Pancake.Compile
open PanZk.Compile PanZk.Compile.Proc
open PanZk.Zkvm.WordCompile
open Dsig.Ir Dsig.Piop Dsig.Compiler.PanCatenaWeld Dsig.Compiler.RegionDescriptor

set_option autoImplicit false

/-! ## The public clock envelope -/

/-- The size class of an operation. The clock an operation consumes is its bucket's fuel and
nothing else, so the clock reveals the bucket only. -/
inductive EnvelopeBucket where
  | small
  | large
  deriving DecidableEq, Repr

/-- Clock ticks an operation of this bucket consumes: the entry call plus explicit padding. -/
def EnvelopeBucket.fuel : EnvelopeBucket → Nat
  | .small => 4
  | .large => 16

theorem EnvelopeBucket.fuel_lt (b : EnvelopeBucket) : b.fuel < 2 ^ 64 := by
  cases b <;> decide

theorem clock_sub_fuel (b : EnvelopeBucket) (clock : Word) (h : b.fuel ≤ clock.toNat) :
    (clock - BitVec.ofNat 64 b.fuel).toNat = clock.toNat - b.fuel := by
  have h1 : (BitVec.ofNat 64 b.fuel).toNat = b.fuel := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt b.fuel_lt
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1]; exact h), h1]

/-! ## Sources, artifacts and certificates -/

/-- The word-level form of one operation of `B`. -/
structure OpSource (B : BushelSpec) where
  /-- The panLang program. -/
  code : List (Name × Pan.Function)
  /-- Its entry function, taking `nargs` one-word arguments. -/
  start : Name
  /-- The unrolling bound of every loop. -/
  bound : Nat
  /-- Variable slots (arguments, then temporaries) and memory cells (state, then deltas). -/
  L : Layout
  bucket : EnvelopeBucket
  nargs : Nat
  ntmp : Nat
  /-- The memory image of a state before the operation. -/
  encMem : B.State → List Word
  /-- The memory image after an accepted step: the new state and the emitted deltas. -/
  encOut : B.State × DeltaVec → List Word
  /-- The argument words of a call: the operation and what the step reads of the context. -/
  encArgs : AuthCtx → B.Params → B.Op → List Word

namespace OpSource

variable {B : BushelSpec} (src : OpSource B)

/-- The returned word and final memory of a step: `1` and the result's image when accepted, `0`
and the unchanged memory when refused. The refusal's reason is not in the image. -/
def image (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op) : Word × List Word :=
  match B.step? c p s o with
  | some r => (1#64, src.encOut r)
  | none => (0#64, src.encMem s)

/-- The machine state the operation starts from. -/
def inSt (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op) (tmp : List Word) (clock : Word) : St :=
  ⟨⟨src.encArgs c p o ++ tmp, src.encMem s, clock, true⟩, false, 0#64, false, false⟩

/-- The machine state the operation must end in. -/
def outSt (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op) (tmp : List Word) (clock : Word) : St :=
  ⟨⟨src.encArgs c p o ++ tmp, (src.image c p s o).2, clock - BitVec.ofNat 64 src.bucket.fuel, true⟩,
    true, (src.image c p s o).1, false, false⟩

end OpSource

/-- What `compileBushelOp` emits. -/
structure OpArtifact where
  params : List Nat
  body : Stmt
  circuit : WordCircuit
  wprog : ByteArray

/-- The word circuit of a procedure body over the source's layout: the circuit of its entry
region with every branch on a known condition resolved (`entryWordRegion`), so a load or store
at a constant address is a copy between the cell's port and a slot. -/
def opCircuit {B : BushelSpec} (src : OpSource B) (body : Stmt) : WordCircuit :=
  compileWordRegion (entryWordRegion src.L body)

/-- Compile an operation: translate the panLang entry function, read it as a procedure body,
lower it to a word circuit, and serialise the circuit as `WPRG` v1 bytes. -/
def compileBushelOp {B : BushelSpec} (src : OpSource B) : Option OpArtifact :=
  (panEntryParams src.code src.start src.bound).map fun pb =>
    { params := pb.1
      body := pb.2
      circuit := opCircuit src pb.2
      wprog := encodeWordCircuitWprg (opCircuit src pb.2) }

/-- The certificate of a compiled operation with procedure body `body`. -/
structure OpCert {B : BushelSpec} (src : OpSource B) (body : Stmt) : Prop where
  entry : panEntryParams src.code src.start src.bound = some (List.range src.nargs, body)
  bound : src.bound < 2 ^ 64
  wf : body.WF src.L (List.range src.nargs)
  cost : regionCost (entryRegion src.L body) ≤ 2 ^ 24
  nvars : src.L.nvars = src.nargs + src.ntmp
  memLen : ∀ s, (src.encMem s).length = src.L.ncells
  outLen : ∀ r, (src.encOut r).length = src.L.ncells
  argsLen : ∀ c p o, (src.encArgs c p o).length = src.nargs
  /-- The compiled body computes `B.step` on encodings, in exactly the bucket's fuel. -/
  refines : ∀ (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op) (tmp : List Word) (clock : Word),
    tmp.length = src.ntmp → src.bucket.fuel ≤ clock.toNat →
      execEntry src.L body (src.inSt c p s o tmp clock) = src.outSt c p s o tmp clock

section Cert

variable {B : BushelSpec} {src : OpSource B} {body : Stmt}

theorem compileBushelOp_eq (cert : OpCert src body) :
    compileBushelOp src = some
      { params := List.range src.nargs
        body := body
        circuit := opCircuit src body
        wprog := encodeWordCircuitWprg (opCircuit src body) } := by
  simp [compileBushelOp, cert.entry]

theorem OpCert.boundsWord (cert : OpCert src body) : body.BoundsWord :=
  panEntryParams_boundsWord cert.entry cert.bound

theorem OpCert.isWord (cert : OpCert src body) : (entryRegion src.L body).IsWord :=
  entryRegion_isWord_scope src.L _ body cert.wf cert.boundsWord

theorem OpCert.wordIsWord (cert : OpCert src body) : (entryWordRegion src.L body).IsWord :=
  entryWordRegion_isWord_scope src.L _ body cert.wf cert.boundsWord

theorem OpCert.shapedIn (cert : OpCert src body) (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op)
    (tmp : List Word) (clock : Word) (htmp : tmp.length = src.ntmp) :
    (src.inSt c p s o tmp clock).m.Shaped src.L :=
  ⟨by simp [OpSource.inSt, cert.argsLen, htmp, cert.nvars], by simp [OpSource.inSt, cert.memLen]⟩

theorem OpCert.imageLen (cert : OpCert src body) (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op) :
    (src.image c p s o).2.length = src.L.ncells := by
  unfold OpSource.image
  cases B.step? c p s o with
  | none => exact cert.memLen s
  | some r => exact cert.outLen r

theorem OpCert.shapedOut (cert : OpCert src body) (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op)
    (tmp : List Word) (clock : Word) (htmp : tmp.length = src.ntmp) :
    (src.outSt c p s o tmp clock).m.Shaped src.L :=
  ⟨by simp [OpSource.outSt, cert.argsLen, htmp, cert.nvars],
    by simp [OpSource.outSt, cert.imageLen]⟩

/-- The region of the compiled body maps the encoded start state to the encoded step result. -/
theorem OpCert.region_eval (cert : OpCert src body) (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op)
    (tmp : List Word) (clock : Word) (htmp : tmp.length = src.ntmp)
    (hfuel : src.bucket.fuel ≤ clock.toNat) :
    (entryRegion src.L body).eval (encodeP src.L (src.inSt c p s o tmp clock)) =
      encodeP src.L (src.outSt c p s o tmp clock) := by
  rw [entryRegion_eval_scope src.L _ body _ (cert.shapedIn c p s o tmp clock htmp) cert.wf
    cert.boundsWord, cert.refines c p s o tmp clock htmp hfuel]

/-! ## Circuit soundness and completeness -/

/-- **Soundness.** A word trace that satisfies the compiled circuit and carries the encoding of
`(c, p, s, o)` on its input ports carries the encoding of `B.step c p s o` on its output ports. -/
theorem bushel_wprg_sound (cert : OpCert src body) (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op)
    (tmp : List Word) (clock : Word) (htmp : tmp.length = src.ntmp)
    (hfuel : src.bucket.fuel ≤ clock.toNat)
    (w : Nat → BitVec 64) (hsat : (opCircuit src body).Sat w)
    (hin : ∀ i : Fin (nPortsP src.L),
      (w i.val).toNat = encodeP src.L (src.inSt c p s o tmp clock) i) :
    ∀ j : Fin (nPortsP src.L),
      (w ((opCircuit src body).outputOffset + j.val)).toNat =
        encodeP src.L (src.outSt c p s o tmp clock) j := by
  obtain ⟨_, hOut⟩ := word_region_eval (entryWordRegion src.L body) cert.wordIsWord w hsat
  intro j
  have hfun : (fun i : Fin (nPortsP src.L) => (w i.val).toNat) =
      encodeP src.L (src.inSt c p s o tmp clock) := funext hin
  have h := hOut j
  rw [hfun, entryWordRegion_eval_eq, cert.region_eval c p s o tmp clock htmp hfuel] at h
  exact h

theorem encodeP_rv (L : Layout) (s : St) (h : nPorts L + 1 < nPortsP L) :
    encodeP L s ⟨nPorts L + 1, h⟩ = s.rv.toNat := by
  have h0 : ¬ (nPorts L + 1 < nPorts L) := by omega
  simp [encodeP, h0]

theorem encodeP_mem (L : Layout) (s : St) (k : Nat) (hk : k < L.ncells)
    (h : L.nvars + k < nPortsP L) :
    encodeP L s ⟨L.nvars + k, h⟩ = (s.m.mem.getD k 0).toNat := by
  have h1 : L.nvars + k < nPorts L := by simp only [nPorts]; omega
  have h2 : ¬ (L.nvars + k < L.nvars) := by omega
  have h3 : L.nvars + k < L.nvars + L.ncells := by omega
  simp only [encodeP, h1, ↓reduceDIte, encode, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]

theorem rvPort_lt (L : Layout) : nPorts L + 1 < nPortsP L := by
  simp only [nPortsP, nPorts]; omega

theorem memPort_lt (L : Layout) (k : Nat) (hk : k < L.ncells) : L.nvars + k < nPortsP L := by
  simp only [nPortsP]; omega

/-- The returned word and the memory ports of a satisfying trace are the step's image. -/
theorem bushel_wprg_ports (cert : OpCert src body) (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op)
    (tmp : List Word) (clock : Word) (htmp : tmp.length = src.ntmp)
    (hfuel : src.bucket.fuel ≤ clock.toNat)
    (w : Nat → BitVec 64) (hsat : (opCircuit src body).Sat w)
    (hin : ∀ i : Fin (nPortsP src.L),
      (w i.val).toNat = encodeP src.L (src.inSt c p s o tmp clock) i) :
    w ((opCircuit src body).outputOffset + (nPorts src.L + 1)) = (src.image c p s o).1 ∧
    ∀ k, k < src.L.ncells →
      w ((opCircuit src body).outputOffset + (src.L.nvars + k)) = (src.image c p s o).2.getD k 0 := by
  have hs := bushel_wprg_sound cert c p s o tmp clock htmp hfuel w hsat hin
  refine ⟨BitVec.eq_of_toNat_eq ?_, fun k hk => BitVec.eq_of_toNat_eq ?_⟩
  · have h := hs ⟨nPorts src.L + 1, rvPort_lt src.L⟩
    rw [encodeP_rv] at h
    exact h
  · have h := hs ⟨src.L.nvars + k, memPort_lt src.L k hk⟩
    rw [encodeP_mem src.L _ k hk] at h
    exact h

/-- **Soundness, as the step relation.** If moreover the returned word of the trace is `1`, the
step was accepted, and the memory ports hold the encoding of its new state and deltas. -/
theorem bushel_wprg_sound_step (cert : OpCert src body) (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op)
    (tmp : List Word) (clock : Word) (htmp : tmp.length = src.ntmp)
    (hfuel : src.bucket.fuel ≤ clock.toNat)
    (w : Nat → BitVec 64) (hsat : (opCircuit src body).Sat w)
    (hin : ∀ i : Fin (nPortsP src.L),
      (w i.val).toNat = encodeP src.L (src.inSt c p s o tmp clock) i)
    (hacc : w ((opCircuit src body).outputOffset + (nPorts src.L + 1)) = 1#64) :
    ∃ s' ds, B.step c p s o = .accepted (s', ds) ∧
      ∀ k, k < src.L.ncells →
        w ((opCircuit src body).outputOffset + (src.L.nvars + k)) =
          (src.encOut (s', ds)).getD k 0 := by
  obtain ⟨hrv, hmem⟩ := bushel_wprg_ports cert c p s o tmp clock htmp hfuel w hsat hin
  rw [hacc] at hrv
  unfold OpSource.image at hrv hmem
  cases hstep : B.step? c p s o with
  | none =>
    rw [hstep] at hrv
    have hne : (1#64 : Word) ≠ 0#64 := by decide
    exact absurd hrv hne
  | some r =>
    rw [hstep] at hmem
    exact ⟨r.1, r.2, B.step?_eq_some.mp hstep, hmem⟩

/-- A rejected step is reported: the returned word of a satisfying trace is `0` and the memory
ports are unchanged. -/
theorem bushel_wprg_sound_reject (cert : OpCert src body) (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op)
    (tmp : List Word) (clock : Word) (htmp : tmp.length = src.ntmp)
    (hfuel : src.bucket.fuel ≤ clock.toNat)
    (w : Nat → BitVec 64) (hsat : (opCircuit src body).Sat w)
    (hin : ∀ i : Fin (nPortsP src.L),
      (w i.val).toNat = encodeP src.L (src.inSt c p s o tmp clock) i)
    (r : B.Refusal) (hstep : B.step c p s o = .refused r) :
    w ((opCircuit src body).outputOffset + (nPorts src.L + 1)) = 0#64 ∧
    ∀ k, k < src.L.ncells →
      w ((opCircuit src body).outputOffset + (src.L.nvars + k)) = (src.encMem s).getD k 0 := by
  have h := bushel_wprg_ports cert c p s o tmp clock htmp hfuel w hsat hin
  have hn : B.step? c p s o = none := B.step?_eq_none.mpr ⟨r, hstep⟩
  unfold OpSource.image at h
  rw [hn] at h
  exact h

/-- **Completeness.** Every state, operation and clock within the bucket has a satisfying word
trace, with the encoded inputs on the input ports and the encoded step result on the outputs. -/
theorem bushel_wprg_complete (cert : OpCert src body) (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op)
    (tmp : List Word) (clock : Word) (htmp : tmp.length = src.ntmp)
    (hfuel : src.bucket.fuel ≤ clock.toNat) :
    ∃ w : Nat → BitVec 64,
      (∀ i : Fin (nPortsP src.L),
        (w i.val).toNat = encodeP src.L (src.inSt c p s o tmp clock) i) ∧
      (opCircuit src body).Sat w ∧
      ∀ j : Fin (nPortsP src.L),
        (w ((opCircuit src body).outputOffset + j.val)).toNat =
          encodeP src.L (src.outSt c p s o tmp clock) j := by
  have hnat : ∀ i : Fin (nPortsP src.L),
      (BitVec.ofNat 64 (encodeP src.L (src.inSt c p s o tmp clock) i)).toNat =
        encodeP src.L (src.inSt c p s o tmp clock) i := fun i => by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (encodeP_lt src.L _ i)
  obtain ⟨w, hin, hsat, hout⟩ := word_region_complete (entryWordRegion src.L body) cert.wordIsWord
    (fun i => BitVec.ofNat 64 (encodeP src.L (src.inSt c p s o tmp clock) i))
  refine ⟨w, fun i => by rw [hin i, hnat], hsat, fun j => ?_⟩
  have h := hout j
  rw [funext hnat, entryWordRegion_eval_eq, cert.region_eval c p s o tmp clock htmp hfuel] at h
  exact h

/-- **Soundness for the emitted bytes.** Any circuit decoded from the emitted `WPRG` bytes is
the compiled circuit, so its satisfying traces compute `B.step`. -/
theorem bushel_wprog_bytes_sound (cert : OpCert src body) (hfit : (opCircuit src body).FitsU32)
    (C : WordCircuit)
    (hdec : decodeWordCircuitWprg (encodeWordCircuitWprg (opCircuit src body)) = .ok C)
    (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op)
    (tmp : List Word) (clock : Word) (htmp : tmp.length = src.ntmp)
    (hfuel : src.bucket.fuel ≤ clock.toNat)
    (w : Nat → BitVec 64) (hsat : C.Sat w)
    (hin : ∀ i : Fin (nPortsP src.L),
      (w i.val).toNat = encodeP src.L (src.inSt c p s o tmp clock) i) :
    ∀ j : Fin (nPortsP src.L),
      (w (C.outputOffset + j.val)).toNat = encodeP src.L (src.outSt c p s o tmp clock) j := by
  rw [decodeWordCircuitWprg_encode _ hfit] at hdec
  cases hdec
  exact bushel_wprg_sound cert c p s o tmp clock htmp hfuel w hsat hin

/-! ## The clock is public -/

/-- **The consumed clock depends on the bucket only.** Two runs of the compiled operation from
the same clock end with the same clock, whatever their parameters, states and operations, and
whether they are accepted or rejected. -/
theorem bushel_fuel_public (cert : OpCert src body)
    (c₁ c₂ : AuthCtx) (p₁ p₂ : B.Params) (s₁ s₂ : B.State) (o₁ o₂ : B.Op) (tmp₁ tmp₂ : List Word)
    (clock : Word)
    (h₁ : tmp₁.length = src.ntmp) (h₂ : tmp₂.length = src.ntmp)
    (hfuel : src.bucket.fuel ≤ clock.toNat) :
    (execEntry src.L body (src.inSt c₁ p₁ s₁ o₁ tmp₁ clock)).m.clock =
      (execEntry src.L body (src.inSt c₂ p₂ s₂ o₂ tmp₂ clock)).m.clock := by
  rw [cert.refines c₁ p₁ s₁ o₁ tmp₁ clock h₁ hfuel, cert.refines c₂ p₂ s₂ o₂ tmp₂ clock h₂ hfuel]
  rfl

theorem bushel_fuel_exact (cert : OpCert src body) (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op)
    (tmp : List Word) (clock : Word) (htmp : tmp.length = src.ntmp)
    (hfuel : src.bucket.fuel ≤ clock.toNat) :
    (execEntry src.L body (src.inSt c p s o tmp clock)).m.clock.toNat =
      clock.toNat - src.bucket.fuel := by
  rw [cert.refines c p s o tmp clock htmp hfuel]
  exact clock_sub_fuel src.bucket clock hfuel

/-! ## Upstream `HOL4.panSem.evaluate` -/

/-- The dsig descriptor of the compiled body is satisfied by its honest witness on the statement
"the encoded start state goes to the encoded step result". -/
theorem OpCert.descriptor_sat (cert : OpCert src body) (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op)
    (tmp : List Word) (clock : Word) (htmp : tmp.length = src.ntmp)
    (hfuel : src.bucket.fuel ≤ clock.toNat) :
    Dsig.Ir.Sat (panDescriptor src.L body)
      (panStatement src.L body (src.inSt c p s o tmp clock) (src.outSt c p s o tmp clock))
      (regionWitness (entryRegion src.L body) (encodeP src.L (src.inSt c p s o tmp clock))) := by
  have hc := compileRegion_complete (entryRegion src.L body) cert.isWord cert.cost
    (encodeP src.L (src.inSt c p s o tmp clock)) (encodeP_lt src.L _)
  rw [cert.region_eval c p s o tmp clock htmp hfuel] at hc
  exact hc

/-- A panLang state holding the encoded memory and the clock holds the start state's
parameters. -/
theorem OpCert.holdsParams (cert : OpCert src body) (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op)
    (tmp : List Word) (clock : Word) (ps : PanState)
    (hmem : ps.memaddrs = addrsFrom src.L.base src.L.ncells ∧
      ps.memory = memFrom src.L.base (src.encMem s) ∧ ps.clock = clock.toNat) :
    HoldsParams src.L (List.range src.nargs) (src.encArgs c p o) (src.inSt c p s o tmp clock) ps := by
  refine ⟨⟨?_, hmem.2.1, hmem.2.2⟩, by simp [cert.argsLen], fun k hk => ?_⟩
  · show ps.memaddrs = addrsFrom src.L.base (src.encMem s).length
    rw [cert.memLen, hmem.1]
  · have hk' : k < (src.encArgs c p o).length := by
      rw [cert.argsLen]; simpa using hk
    show (src.encArgs c p o ++ tmp).getD (List.range src.nargs)[k] 0 = (src.encArgs c p o).getD k 0
    rw [List.getElem_range, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hk']

/-- **`HOL4.panSem.evaluate` computes the step**, in any HOL model satisfying the `panSem`
evaluation equations: the entry call on the operation's argument words, from a state holding the
encoded memory, returns the accept word, leaves the encoding of the step's result in memory, and
consumes the bucket's fuel. -/
theorem bushel_hol_panSem_sound (cert : OpCert src body)
    (M : Model) (R : PanSemRep M) (hEqs : PanEvaluateEquations M R)
    (hInj : ∀ r1 s1 r2 s2,
      R.pair (R.encOptRes r1) (R.encState s1) = R.pair (R.encOptRes r2) (R.encState s2) →
      r1 = r2 ∧ s1 = s2)
    (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op) (clock : Word)
    (hfuel : src.bucket.fuel ≤ clock.toNat)
    (ps : PanState) (hready : PanReady src.code ps)
    (hmem : ps.memaddrs = addrsFrom src.L.base src.L.ncells ∧
      ps.memory = memFrom src.L.base (src.encMem s) ∧ ps.clock = clock.toNat)
    (hCodeSh : noShMemCode ps.code) (hWF : StateWF ps)
    (res : Option PanResult) (ps1 : PanState)
    (hhol : R.holEvaluate
        (R.pair (R.encProg (.Call none src.start ((src.encArgs c p o).map .Const))) (R.encState ps)) =
      R.pair (R.encOptRes res) (R.encState ps1))
    (hres : res ≠ some .Error) :
    ∃ v, res = some (.Return v) ∧
      ((Pan.flatten v).head? = some (.Word (src.image c p s o).1) ∨
        (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ (src.image c p s o).1 = 0)) ∧
      ps1.memaddrs = addrsFrom src.L.base src.L.ncells ∧
      ps1.memory = memFrom src.L.base (src.image c p s o).2 ∧
      ps1.clock = clock.toNat - src.bucket.fuel := by
  have htmp : (List.replicate src.ntmp (0 : Word)).length = src.ntmp := List.length_replicate
  obtain ⟨v, hv, hw, hma, hmm, hck⟩ := hol_panSem_params_sound M R hEqs hInj src.code src.start
    src.bound (List.range src.nargs) body cert.entry cert.bound src.L cert.wf cert.cost
    (src.encArgs c p o) (src.inSt c p s o _ clock) (src.outSt c p s o _ clock)
    (cert.shapedIn c p s o _ clock htmp) rfl (cert.shapedOut c p s o _ clock htmp) rfl _
    (cert.descriptor_sat c p s o _ clock htmp hfuel) ps hready
    (cert.holdsParams c p s o _ clock ps hmem) hCodeSh hWF res ps1 hhol hres
  refine ⟨v, hv, hw, ?_, hmm, ?_⟩
  · rw [hma]
    show addrsFrom src.L.base (src.image c p s o).2.length = _
    rw [cert.imageLen]
  · rw [hck]
    exact clock_sub_fuel src.bucket clock hfuel

/-- **`HOL4.panSem.evaluate` of the linked upstream article computes the step.** As
`bushel_hol_panSem_sound`, with the evaluation equations discharged by the checked and linked
`panSem` article. -/
theorem bushel_linked_article_panSem_sound (cert : OpCert src body)
    {arts : List (String × Report)}
    (hchk : ∀ a, a ∈ arts → checkText a.1 = .ok a.2)
    {order : List (List XFThm) → List DefKey}
    {Dx : List LinkDefX} {ls : List (List XFThm)} {u : List XFAx}
    (hlink : linkFastSem (arts.map Prod.snd) order = .ok (Dx, ls, u))
    (hnb : noBaseRedefB Dx = true) (V : NeVar)
    (hRes : Sat ((residualOpenF Dx u).map fun a => forgetAx a.ax) (linkModel (eLD Dx) V))
    {panArt : String × Report} (hpanMem : panArt ∈ arts)
    {th : Thm} (hth : th ∈ panArt.2.exports)
    (hExact : checkPanSemEvaluateExact th = true)
    (A : PanSemArticleModel (linkModel (eLD Dx) V))
    (hInj : ∀ r1 s1 r2 s2,
      A.rep.pair (A.rep.encOptRes r1) (A.rep.encState s1) =
      A.rep.pair (A.rep.encOptRes r2) (A.rep.encState s2) →
      r1 = r2 ∧ s1 = s2)
    (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op) (clock : Word)
    (hfuel : src.bucket.fuel ≤ clock.toNat)
    (ps : PanState) (hready : PanReady src.code ps)
    (hmem : ps.memaddrs = addrsFrom src.L.base src.L.ncells ∧
      ps.memory = memFrom src.L.base (src.encMem s) ∧ ps.clock = clock.toNat)
    (hCodeSh : noShMemCode ps.code) (hWF : StateWF ps)
    (res : Option PanResult) (ps1 : PanState)
    (hhol : A.rep.holEvaluate
        (A.rep.pair (A.rep.encProg (.Call none src.start ((src.encArgs c p o).map .Const)))
          (A.rep.encState ps)) =
      A.rep.pair (A.rep.encOptRes res) (A.rep.encState ps1))
    (hres : res ≠ some .Error) :
    ∃ v, res = some (.Return v) ∧
      ((Pan.flatten v).head? = some (.Word (src.image c p s o).1) ∨
        (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ (src.image c p s o).1 = 0)) ∧
      ps1.memaddrs = addrsFrom src.L.base src.L.ncells ∧
      ps1.memory = memFrom src.L.base (src.image c p s o).2 ∧
      ps1.clock = clock.toNat - src.bucket.fuel := by
  have htmp : (List.replicate src.ntmp (0 : Word)).length = src.ntmp := List.length_replicate
  obtain ⟨v, hv, hw, hma, hmm, hck⟩ := hol_linked_article_panSem_params_sound hchk hlink hnb V
    hRes hpanMem hth hExact A hInj src.code src.start
    src.bound (List.range src.nargs) body cert.entry cert.bound src.L cert.wf cert.cost
    (src.encArgs c p o) (src.inSt c p s o _ clock) (src.outSt c p s o _ clock)
    (cert.shapedIn c p s o _ clock htmp) rfl (cert.shapedOut c p s o _ clock htmp) rfl _
    (cert.descriptor_sat c p s o _ clock htmp hfuel) ps hready
    (cert.holdsParams c p s o _ clock ps hmem) hCodeSh hWF res ps1 hhol hres
  refine ⟨v, hv, hw, ?_, hmm, ?_⟩
  · rw [hma]
    show addrsFrom src.L.base (src.image c p s o).2.length = _
    rw [cert.imageLen]
  · rw [hck]
    exact clock_sub_fuel src.bucket clock hfuel

/-- Linking left no open axiom: every assumption of every article was discharged by a definition,
an import or a base axiom instance. -/
def linkClosed (Dx : List LinkDefX) (u : List XFAx) : Bool := (residualOpenF Dx u).isEmpty

/-- **A closure that carries an open axiom is not closed.** -/
theorem linkClosed_false_of_residual {Dx : List LinkDefX} {u : List XFAx} {a : XFAx}
    (h : a ∈ residualOpenF Dx u) : linkClosed Dx u = false := by
  unfold linkClosed
  cases hr : residualOpenF Dx u with
  | nil => rw [hr] at h; cases h
  | cons _ _ => rfl

/-- **`HOL4.panSem.evaluate` of a closed linked closure computes the step.** As
`bushel_linked_article_panSem_sound`, with the assumption on residual axioms replaced by the
check that there are none. -/
theorem bushel_closed_article_panSem_sound (cert : OpCert src body)
    {arts : List (String × Report)}
    (hchk : ∀ a, a ∈ arts → checkText a.1 = .ok a.2)
    {order : List (List XFThm) → List DefKey}
    {Dx : List LinkDefX} {ls : List (List XFThm)} {u : List XFAx}
    (hlink : linkFastSem (arts.map Prod.snd) order = .ok (Dx, ls, u))
    (hnb : noBaseRedefB Dx = true) (V : NeVar)
    (hclosed : linkClosed Dx u = true)
    {panArt : String × Report} (hpanMem : panArt ∈ arts)
    {th : Thm} (hth : th ∈ panArt.2.exports)
    (hExact : checkPanSemEvaluateExact th = true)
    (A : PanSemArticleModel (linkModel (eLD Dx) V))
    (hInj : ∀ r1 s1 r2 s2,
      A.rep.pair (A.rep.encOptRes r1) (A.rep.encState s1) =
      A.rep.pair (A.rep.encOptRes r2) (A.rep.encState s2) →
      r1 = r2 ∧ s1 = s2)
    (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op) (clock : Word)
    (hfuel : src.bucket.fuel ≤ clock.toNat)
    (ps : PanState) (hready : PanReady src.code ps)
    (hmem : ps.memaddrs = addrsFrom src.L.base src.L.ncells ∧
      ps.memory = memFrom src.L.base (src.encMem s) ∧ ps.clock = clock.toNat)
    (hCodeSh : noShMemCode ps.code) (hWF : StateWF ps)
    (res : Option PanResult) (ps1 : PanState)
    (hhol : A.rep.holEvaluate
        (A.rep.pair (A.rep.encProg (.Call none src.start ((src.encArgs c p o).map .Const)))
          (A.rep.encState ps)) =
      A.rep.pair (A.rep.encOptRes res) (A.rep.encState ps1))
    (hres : res ≠ some .Error) :
    ∃ v, res = some (.Return v) ∧
      ((Pan.flatten v).head? = some (.Word (src.image c p s o).1) ∨
        (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ (src.image c p s o).1 = 0)) ∧
      ps1.memaddrs = addrsFrom src.L.base src.L.ncells ∧
      ps1.memory = memFrom src.L.base (src.image c p s o).2 ∧
      ps1.clock = clock.toNat - src.bucket.fuel := by
  have hRes : Sat ((residualOpenF Dx u).map fun a => forgetAx a.ax) (linkModel (eLD Dx) V) := by
    rw [List.isEmpty_iff.mp hclosed]
    exact ⟨fun _ q hq => by simp at hq, fun _ _ q hq => by simp at hq⟩
  exact bushel_linked_article_panSem_sound cert hchk hlink hnb V hRes hpanMem hth hExact A hInj
    c p s o clock hfuel ps hready hmem hCodeSh hWF res ps1 hhol hres

/-- **A satisfying `WPRG` trace agrees with `HOL4.panSem.evaluate`.** The returned word of the
trace is the word the linked upstream evaluator returns, and the memory ports of the trace are
the cells of the evaluator's final memory. -/
theorem bushel_wprg_hol_agree (cert : OpCert src body)
    {arts : List (String × Report)}
    (hchk : ∀ a, a ∈ arts → checkText a.1 = .ok a.2)
    {order : List (List XFThm) → List DefKey}
    {Dx : List LinkDefX} {ls : List (List XFThm)} {u : List XFAx}
    (hlink : linkFastSem (arts.map Prod.snd) order = .ok (Dx, ls, u))
    (hnb : noBaseRedefB Dx = true) (V : NeVar)
    (hRes : Sat ((residualOpenF Dx u).map fun a => forgetAx a.ax) (linkModel (eLD Dx) V))
    {panArt : String × Report} (hpanMem : panArt ∈ arts)
    {th : Thm} (hth : th ∈ panArt.2.exports)
    (hExact : checkPanSemEvaluateExact th = true)
    (A : PanSemArticleModel (linkModel (eLD Dx) V))
    (hInj : ∀ r1 s1 r2 s2,
      A.rep.pair (A.rep.encOptRes r1) (A.rep.encState s1) =
      A.rep.pair (A.rep.encOptRes r2) (A.rep.encState s2) →
      r1 = r2 ∧ s1 = s2)
    (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op) (tmp : List Word) (clock : Word)
    (htmp : tmp.length = src.ntmp) (hfuel : src.bucket.fuel ≤ clock.toNat)
    (w : Nat → BitVec 64) (hsat : (opCircuit src body).Sat w)
    (hin : ∀ i : Fin (nPortsP src.L),
      (w i.val).toNat = encodeP src.L (src.inSt c p s o tmp clock) i)
    (ps : PanState) (hready : PanReady src.code ps)
    (hmem : ps.memaddrs = addrsFrom src.L.base src.L.ncells ∧
      ps.memory = memFrom src.L.base (src.encMem s) ∧ ps.clock = clock.toNat)
    (hCodeSh : noShMemCode ps.code) (hWF : StateWF ps)
    (res : Option PanResult) (ps1 : PanState)
    (hhol : A.rep.holEvaluate
        (A.rep.pair (A.rep.encProg (.Call none src.start ((src.encArgs c p o).map .Const)))
          (A.rep.encState ps)) =
      A.rep.pair (A.rep.encOptRes res) (A.rep.encState ps1))
    (hres : res ≠ some .Error) :
    ∃ v mem, res = some (.Return v) ∧
      ((Pan.flatten v).head? =
          some (.Word (w ((opCircuit src body).outputOffset + (nPorts src.L + 1)))) ∨
        (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧
          w ((opCircuit src body).outputOffset + (nPorts src.L + 1)) = 0)) ∧
      ps1.memory = memFrom src.L.base mem ∧ mem.length = src.L.ncells ∧
      ∀ k, k < src.L.ncells →
        w ((opCircuit src body).outputOffset + (src.L.nvars + k)) = mem.getD k 0 := by
  obtain ⟨hrv, hports⟩ := bushel_wprg_ports cert c p s o tmp clock htmp hfuel w hsat hin
  obtain ⟨v, hv, hw, _, hmm, _⟩ := bushel_linked_article_panSem_sound cert hchk hlink hnb V hRes
    hpanMem hth hExact A hInj c p s o clock hfuel ps hready hmem hCodeSh hWF res ps1 hhol hres
  exact ⟨v, (src.image c p s o).2, hv, by rw [hrv]; exact hw, hmm, cert.imageLen c p s o, hports⟩

end Cert

end PanZk.Bushel
