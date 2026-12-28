-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredFoldSound

/-!
# One child proof for a bound leg

The outer entry is always 9. The registered wrapper fixes the inner entry at 0 for
`ssq_rvcfg_wrap_v1` or 9 for `ssq_bound_wrap_v1` (including MASP). Both state books
use four argument words and 17 outputs. Each verifies one transparent child and
publishes its pre-root, settled root and all 17 outputs unchanged.

The wrapper descriptor in the account key selects the program. The four argument
words pin the child descriptor digest and its arguments with the same commitment
in both programs, `H (H ⟨0x5353515752415031, 0, 0, 0⟩ inner_shape) inner_args`.

## RV64IMC and Portfolio-KV with inner entry 0

An unwrapped proof of a guest exceeds `ClosingBook::room()` (4,608 word checks of region 7, 3,145,728 arena words) and can
exceed `ProgramCall::MAX_BYTES`, so it cannot settle on L1 by itself. This book is meant to bring it under both.

Its size grows with the child's: it absorbs the child's shape and evaluates every wired copy in it. No proof of this book has
been made. For the guest `ssq_lending_swap` (4,435 steps) the child's wiring lists 196,624 word copies, 196,608 of them the
operands of the multiplier (8,192 slots, 8 products of 3 words). `--descriptor` did not finish on that shape in 52 minutes.
Such a child needs its multiplier operands wired by stride, with a closed form that the verifier evaluates, or far fewer steps.
-/

namespace PanZk.Zkvm.SolanaSquared.RvCfgWrap

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentMachine (machineBook ids has_of IsMachine Child describes nameOf readBy IsProof)
open PanZk.Zkvm.TransparentDuplex (realSponge)

set_option autoImplicit false
set_option maxRecDepth 1500
set_option maxHeartbeats 2000000

def wrapTag : Word := 0x5353515752415031#64  -- "SSQWRAP1"
def entryId : Nat := 9
def bookName : String := "ssq_rvcfg_wrap_v1"

/-- Outer registration terms pinning the inner descriptor digest `shape` and inner arguments `args`. -/
def wrapTerms (H : Comp) (shape args : Dg) : Dg :=
  H (H ⟨wrapTag, 0#64, 0#64, 0#64⟩ shape) args

/-- Copy `k` output words starting at offset `i` from the child's out record `guest` into a cons spine. -/
def copyOutsM (guest zero : W .u64) (i : Nat) : Nat → SemM (W .u64)
  | 0 => pure zero
  | n + 1 => do
    let w ← wordM guest (nameWords + outsAt + i)
    let tail ← copyOutsM guest zero (i + 1) n
    let cell ← consAllocW w tail
    pure cell.fromConsPtr

/-- The registration fixes the child entry in the program. The witness cannot select it. -/
inductive Kind where
  | rvCfg
  | bound

def Kind.entry : Kind → Word
  | .rvCfg => 0#64
  | .bound => 9#64

def Kind.regionName : Kind → String
  | .rvCfg => "rvcfg_wrap"
  | .bound => "bound_wrap"

/-- Reuse the existing zero wire in the original registration to preserve its serialized key. -/
def entryM (k : Kind) (zero : W .u64) : SemM (W .u64) :=
  match k with
  | .rvCfg => pure zero
  | .bound => constW 9#64

/-- Outer region 9 checks one child with a fixed entry, zero arguments, fuel 2^32 and
success. Bind its descriptor and instance to the registration, compare pre-roots, and
publish its settled root and all 17 outputs. -/
def entryFor (k : Kind) : SemM (W .u64) := do
  let zero ← constW 0#64
  let fuel ← constW 0x100000000#64
  let (base, _) ← consReadW zero.toConsPtr
  let guest ← childM base
  let shape ← fourM (fun i => wordM guest (0 + i)) 0
  let args ← fourM (fun i => wordM guest (nameWords + i)) instAt
  let tag ← constW wrapTag
  let h0 ← hashD ⟨tag, zero, zero, zero⟩ shape
  let terms ← hashD h0 args
  sameD terms (dwAt 6)
  let inner ← entryM k zero
  requireEqW (← wordM guest (nameWords + 0)) inner
  requireEqW (← wordM guest (nameWords + 1)) zero
  requireEqW (← wordM guest (nameWords + 2)) zero
  requireEqW (← wordM guest (nameWords + 3)) fuel
  requireEqW (← wordM guest (nameWords + 10)) zero
  let pre ← fourM (fun i => wordM guest (nameWords + i)) preAt
  sameD pre (dwAt 2)
  let post ← fourM (fun i => wordM guest (nameWords + i)) settledAt
  let root ← allocD post
  let outs ← copyOutsM guest zero 0 17
  let ret ← consAllocW root.fromHashPtr outs
  pure ret.fromConsPtr

def bookFor (k : Kind) : SemBook :=
  { name := match k with
      | .rvCfg => bookName
      | .bound => "ssq_bound_wrap_v1"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := machineBook.srcs ++ [SemM.regionC entryId k.regionName 1 8 (entryFor k)] }

def wrapEntry := entryFor .rvCfg
def rvCfgWrapBook := bookFor .rvCfg
def boundWrapBook := bookFor .bound

private def stateBytes (book : SemBook) : ByteArray :=
  encodeStateBook book ⟨4, 17⟩

def emit (dest : String) : IO Unit :=
  IO.FS.writeBinFile dest (stateBytes rvCfgWrapBook)

def emitBound (dest : String) : IO Unit :=
  IO.FS.writeBinFile dest (stateBytes boundWrapBook)

-- Pin the entire SVS1 encoding, including both state entries, just as
-- SemVmProgram::from_lean_state_book_bytes does. The first digest comes from the original entry-zero book.
open PanZk.Zkvm.SemVmBookDigest in
private def stateDigest (book : SemBook) : String :=
  let bytes := stateBytes book
  String.join ((Dsig.Emit.turboShake256List bytes.data.toList bookDomain digestBytes).map hexByte)

#guard stateDigest rvCfgWrapBook ==
  "a833e2dda2d6740b1a0c819b9e70cc67364ed723127a7351c77e0a60c7da929f3127a0ba3fbfdbdc9cb18632d4b17729"
#guard stateDigest boundWrapBook ==
  "b7468ef7efcf07cc727b3c380363c330bcd7dd894a25f1402738127460fe55660de05628370993f85793a2f49569533d"

/-! ## Whole-book soundness -/

section Soundness
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

/-- Verified child execution at heap `base`. -/
structure CheckedChild (C : SRec → Prop) (mem : Heap) (base : Word) : Prop where
  even : base.getLsbD 0 = false
  low : base.toNat < 2 ^ 32
  run : ∃ f f', C ⟨0#64, 0#64, base, f, (mem (base + 4#64)).2, f', 0#64, []⟩

/-- Output stream of the child verifier at `base`. -/
def stated (mem : Heap) (base : Word) : Nat → Word :=
  heapStream mem (base + (mem (base + 4#64)).2)

/-- Result of an accepted entry run, including both compression queries. -/
def WrappedFor (k : Kind) (H : Comp) (Q : Asked) (C : SRec → Prop) (mem : Heap) (pre terms : Dg) (ret : Word) : Prop :=
  let base := (mem 0#64).1
  let s := stated mem base
  let shape := dgS s 0
  let args := dgS s (nameWords + instAt)
  CheckedChild C mem base ∧
  terms = wrapTerms H shape args ∧
  Q ⟨wrapTag, 0#64, 0#64, 0#64⟩ shape ∧
  Q (H ⟨wrapTag, 0#64, 0#64, 0#64⟩ shape) args ∧
  s (nameWords + 0) = k.entry ∧
  s (nameWords + 1) = 0#64 ∧
  s (nameWords + 2) = 0#64 ∧
  s (nameWords + 3) = 0x100000000#64 ∧
  s (nameWords + 10) = 0#64 ∧
  dgS s (nameWords + preAt) = pre ∧
  dgS s (nameWords + settledAt) = recAt mem (mem ret).1 ∧
  ∀ j < 17, spineWord mem (mem ret).2 j = s (nameWords + outsAt + j)

def Wrapped := WrappedFor .rvCfg

private theorem spine_succ (mem : Heap) (p : Word) (i : Nat) :
    spinePtr mem p (i + 1) = spinePtr mem (mem p).2 i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun q => (mem q).2) ih

theorem copyOutsM_bwp (k i : Nat) {guest z : W .u64} (hg : guest.id < n) (hz : z.id < n) :
    SemBWP mem sponge C V g true n es (copyOutsM guest z i k) (fun ret m _ =>
      n ≤ m ∧ ret.id < m ∧ ∀ j < k,
        spineWord mem (V ret.id) j = heapStream mem (V guest.id) (nameWords + outsAt + (i + j))) := by
  induction k generalizing i n es with
  | zero => exact .pure fun _ _ _ => ⟨Nat.le_refl _, hz, by simp⟩
  | succ k ih =>
    unfold copyOutsM
    bfrag wordM_bwp hg _ with w hw
    bfrag ih _ (by omega) (by omega) with tail ht
    bstep cell hc
    refine .pure fun _ _ _ => ⟨by omega, by wlt, fun j hj => ?_⟩
    cases j with
    | zero => simp only [W.fromConsPtr, spineWord, spinePtr, hc, Nat.add_zero]; exact hw
    | succ j =>
      simp only [W.fromConsPtr, spineWord, spine_succ, hc]
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact ht j (by omega)

private theorem entryM_bwp (k : Kind) {z : W .u64} (hz : z.id < n) (h : V z.id = 0#64) :
    SemBWP mem sponge C V g true n es (entryM k z) (fun w m _ =>
      n ≤ m ∧ w.id < m ∧ V w.id = k.entry) := by
  cases k with
  | rvCfg => exact .pure fun _ _ _ => ⟨Nat.le_refl _, hz, h⟩
  | bound =>
    exact (SemBWP.of_semWP (wp_constW 9#64)).weaken fun _ _ _ _ hw =>
      ⟨Nat.le_of_lt hw.1, hw.2.1, hw.2.2.2⟩

theorem entryFor_bwp (k : Kind) (hs : IsComp H Q sponge) :
    SemBWP mem sponge C V ⟨10⟩ true 11 es (entryFor k) (fun w _ _ =>
      WrappedFor k H Q C mem ((dwAt 2).v V) ((dwAt 6).v V) (V w.id)) := by
  unfold entryFor
  bstep zero hz
  bstep fuel hfuel
  bstep base hb
  bfrag childM_bwp (by wlt) with guest hguest
  obtain ⟨ge, gl, gc, gv⟩ := hguest
  bfrag fourM_bwp (by omega) _ _ with shape hshape
  bfrag fourM_bwp (by omega) _ _ with args hargs
  bstep tag htag
  bfrag hashD_bwp hs (by dlt) (by dlt) with h0 hh0
  bfrag hashD_bwp hs (by dlt) (by dlt) with terms hterms
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, et⟩
  bfrag entryM_bwp k (by omega) hz with inner hinner
  bfrag wordM_bwp (by omega) _ with wEnt hwEnt
  bstep okEnt hokEnt
  bfrag wordM_bwp (by omega) _ with wA0 hwA0
  bstep okA0 hokA0
  bfrag wordM_bwp (by omega) _ with wA1 hwA1
  bstep okA1 hokA1
  bfrag wordM_bwp (by omega) _ with wFuel hwFuel
  bstep okFuel hokFuel
  bfrag wordM_bwp (by omega) _ with status hst
  bstep ok hok
  bfrag fourM_bwp (by omega) _ _ with pre hpre
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, epre⟩
  bfrag fourM_bwp (by omega) _ _ with post hpost
  bfrag allocD_bwp (by dlt) with root hroot
  bfrag copyOutsM_bwp _ _ (by omega) (by omega) with outs hout
  bstep ret er
  refine .pure fun _ _ _ => ?_
  have hbase : V base.1.id = (mem 0#64).1 := by simpa only [W.toConsPtr, hz] using hb.1
  rw [hbase] at ge gl gc gv
  have htagD : DW.v V ⟨tag, zero, zero, zero⟩ = ⟨wrapTag, 0#64, 0#64, 0#64⟩ := Dg.ext htag hz hz hz
  obtain ⟨eh0, qh0⟩ := hh0
  obtain ⟨etm, qtm⟩ := hterms
  rw [htagD, hshape, gv] at eh0 qh0
  rw [eh0, hargs, gv] at etm qtm
  rw [gv] at hwEnt hwA0 hwA1 hwFuel hst hpre hpost
  simp only [gv, Nat.zero_add] at hout
  refine ⟨⟨ge, gl, gc⟩, ?_, qh0, qtm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (et rfl).symm.trans etm
  · exact hwEnt.symm.trans (hokEnt.trans hinner)
  · exact hwA0.symm.trans (hokA0.trans hz)
  · exact hwA1.symm.trans (hokA1.trans hz)
  · exact hwFuel.symm.trans (hokFuel.trans hfuel)
  · exact hst.symm.trans (hok.trans hz)
  · exact hpre.symm.trans (epre rfl)
  · dsimp only [W.fromConsPtr, W.fromHashPtr] at er ⊢
    rw [er]
    exact hpost.symm.trans hroot.symm
  · dsimp only [W.fromConsPtr] at er ⊢
    rw [er]
    exact hout

theorem bookFor_ids (k : Kind) : (bookFor k).srcs.map (·.regionId) = List.range 10 := by
  show (machineBook.srcs ++ _).map (·.regionId) = _
  rw [List.map_append, ids]
  obtain ⟨e, _, _, _⟩ := semRegionC_no_slots entryId k.regionName 1 8 (entryFor k)
  simp only [List.map_cons, List.map_nil, e]
  rfl

theorem bookFor_installed (k : Kind) : IsMachine (bookFor k) := by
  have h := has_of (bookFor k) 10 (by decide) (bookFor_ids k)
  exact ⟨h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl, h 4 _ rfl, h 5 _ rfl, h 6 _ rfl, h 7 _ rfl, h 8 _ rfl⟩

/-- Move the book's checked log into the postcondition before instantiating the
entry program, keeping the compiler's operation list opaque during elaboration. -/
private theorem entry_wp {p : SemM (W .u64)} {post : Word → Prop}
    (h : SemBWP mem sponge C V ⟨10⟩ true 11 es p (fun w _ _ => post (V w.id))) :
    SemWP V ⟨10⟩ true 11 es p (fun w _ final =>
      (∀ qr ∈ final.log, EnvLogOk mem sponge C qr) → post (V w.id)) :=
  ⟨fun l g b a st log => h.hold l g b a st log⟩

/-- The accepted outer entry fixes the child header and terms and forwards both roots
and the entire output spine. The only subcall is checked by the installed verifier. -/
theorem bookFor_sound (k : Kind) (hs : IsComp H Q sponge) (s : SRec)
    (run : BookSem (bookFor k) mem sponge s) (region : s.region = 9#64) (ok : s.status = 0#64) :
    WrappedFor k H Q (BookSem (bookFor k) mem sponge) mem (dgAt s.carry 0) (dgAt s.carry 4) s.ret := by
  have hentry := (has_of (bookFor k) 10 (by decide) (bookFor_ids k) 9
    (SemM.regionC entryId k.regionName 1 8 (entryFor k)) rfl).unique
  cases run with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hid, hclen, rs, hret, _, hstatus, hfilt, hlogOk⟩ := hruns
    have he := hentry src hsrc (hid.trans region)
    subst he
    obtain ⟨hc, _, _, _⟩ := semRegionC_no_slots entryId k.regionName 1 8 (entryFor k)
    have hnc : (SemM.regionC entryId k.regionName 1 8 (entryFor k)).ncarry = 8 := by rw [hc]
    rw [hnc] at hclen
    have hlog : ∀ qr ∈ (evalSrc (SemM.regionC entryId k.regionName 1 8 (entryFor k)) s.arg0 s.arg1 s.fuelIn s.carry rs).log,
        EnvLogOk mem sponge (BookSem (bookFor k) mem sponge) qr := by
      intro qr hqr
      refine ⟨hlogOk qr hqr, fun c h => hcalls c ?_⟩
      rw [← hfilt]
      exact List.mem_filterMap.mpr ⟨qr, hqr, h⟩
    have key := (SemM.evalSrcC_wp entryId k.regionName 1 8 (entryFor k) s.arg0 s.arg1 s.fuelIn s.carry hclen rs
      (fun ret log => (∀ qr ∈ log, EnvLogOk mem sponge (BookSem (bookFor k) mem sponge) qr) →
        WrappedFor k H Q (BookSem (bookFor k) mem sponge) mem (dgAt s.carry 0) (dgAt s.carry 4) ret)
      (fun V es₁ _ _ hvc _ => by
        apply entry_wp (post := WrappedFor k H Q (BookSem (bookFor k) mem sponge) mem
          (dgAt s.carry 0) (dgAt s.carry 4))
        have hd : ∀ j (_ : j + 3 < 8), DW.v V (dwAt (2 + j)) = dgAt s.carry j := fun j hj =>
          Dg.ext (hvc j (by omega)) (hvc (j + 1) (by omega)) (hvc (j + 2) (by omega)) (hvc (j + 3) (by omega))
        rw [← hd 0 (by decide), ← hd 4 (by decide)]
        exact entryFor_bwp k hs)
      (hstatus.trans ok)).2 hlog
    rw [hret] at key
    exact key

/-! The original entry-zero API and the new entry-nine specialization. -/

theorem wrapEntry_bwp (hs : IsComp H Q sponge) :
    SemBWP mem sponge C V ⟨10⟩ true 11 es wrapEntry (fun w _ _ =>
      Wrapped H Q C mem ((dwAt 2).v V) ((dwAt 6).v V) (V w.id)) :=
  entryFor_bwp .rvCfg hs

theorem book_ids : rvCfgWrapBook.srcs.map (·.regionId) = List.range 10 := bookFor_ids .rvCfg

theorem installed : IsMachine rvCfgWrapBook := bookFor_installed .rvCfg

theorem rvCfgWrap_sound (hs : IsComp H Q sponge) (s : SRec)
    (run : BookSem rvCfgWrapBook mem sponge s) (region : s.region = 9#64) (ok : s.status = 0#64) :
    Wrapped H Q (BookSem rvCfgWrapBook mem sponge) mem (dgAt s.carry 0) (dgAt s.carry 4) s.ret :=
  bookFor_sound .rvCfg hs s run region ok

theorem boundWrap_sound (hs : IsComp H Q sponge) (s : SRec)
    (run : BookSem boundWrapBook mem sponge s) (region : s.region = 9#64) (ok : s.status = 0#64) :
    WrappedFor .bound H Q (BookSem boundWrapBook mem sponge) mem (dgAt s.carry 0) (dgAt s.carry 4) s.ret :=
  bookFor_sound .bound hs s run region ok

/-- Extract a genuine inner `TransparentMachine.IsProof` for the pinned descriptor `D`,
or produce an explicit descriptor-name collision. -/
theorem CheckedChild.proofFor (k : Kind) {dom : UInt8} {base : Word} {D : List Word}
    (h : CheckedChild (BookSem (bookFor k) mem (realSponge 12 dom)) mem base)
    (name : dgS (stated mem base) 0 = dgS (fun j => (nameOf 12 D).getD j 0#64) 0)
    (c : Child) (hD : describes D c = true) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : TransparentRun.Streams, IsProof c S ∧ ∀ j w, c.stated[j]? = some w → stated mem base (nameWords + j) = S 0 w :=
  called_proof (bookFor_installed k) h.even h.low h.run name c hD

theorem CheckedChild.proof {dom : UInt8} {base : Word} {D : List Word}
    (h : CheckedChild (BookSem rvCfgWrapBook mem (realSponge 12 dom)) mem base)
    (name : dgS (stated mem base) 0 = dgS (fun j => (nameOf 12 D).getD j 0#64) 0)
    (c : Child) (hD : describes D c = true) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : TransparentRun.Streams, IsProof c S ∧ ∀ j w, c.stated[j]? = some w → stated mem base (nameWords + j) = S 0 w :=
  CheckedChild.proofFor .rvCfg h name c hD

/-! ## What the registered child's proof states -/

/-- The fields of the child statement that the wrapper checks or publishes.
The child's return pointer and remaining fuel are local to its own execution. -/
structure Forwarded (k : Kind) (st : Nat → Word) (args pre post : Dg) (outs : Nat → Word) : Prop where
  entry : st 0 = k.entry
  arg0 : st 1 = 0#64
  arg1 : st 2 = 0#64
  fuel : st 3 = 0x100000000#64
  ok : st 10 = 0#64
  terms : dgS st instAt = args
  before : dgS st preAt = pre
  after : dgS st settledAt = post
  outputs : ∀ j < 17, st (outsAt + j) = outs j

/-- The same child statement cannot serve both registrations, even with identical terms. -/
theorem Forwarded.unique {k l : Kind} {st : Nat → Word} {a p q a' p' q' : Dg} {o o' : Nat → Word}
    (h : Forwarded k st a p q o) (h' : Forwarded l st a' p' q' o') : k = l := by
  have e := h.entry.symm.trans h'.entry
  cases k <;> cases l <;> first | rfl | exact absurd e (by decide)

/-- The compression used in the two terms queries of a TurboSHAKE12 book. -/
def compression (a b : Dg) : Dg :=
  dgAt (SemVmLinks.spongeOutOf 12 0x1f (a.words ++ b.words)) 0

private theorem compression_real :
    IsComp compression (fun a b => ∃ r : Dg, realSponge 12 0x1f (a.words ++ b.words ++ r.words))
      (realSponge 12 0x1f) := by
  intro a b r hr
  have e := SemVmLinks.spongeReal_append (inp := a.words ++ b.words) (out := r.words) rfl
    (SemVmLinks.spongeReal_of_length hr (by simp [Dg.words]))
  exact ⟨congrArg (fun ws => dgAt ws 0) e, r, hr⟩

/-- The exact statement selected by the registered descriptor. Its length is checked below
so no forwarded word can be supplied by the default of `getD`. -/
def childStatement (c : Child) (S : TransparentRun.Streams) (i : Nat) : Word :=
  S 0 (c.stated.getD i 0)

/-- From an accepted wrapper run under the registered terms, recover a proof of the
registered child with all forwarded fields on its actual absorbed stream. The alternatives
give the specific different inputs with equal terms or equal descriptor names. No global
injectivity of a fixed-width hash is assumed. -/
theorem registered_child (k : Kind) {s : SRec}
    (run : BookSem (bookFor k) mem (realSponge 12 0x1f) s)
    (region : s.region = 9#64) (ok : s.status = 0#64)
    (D : List Word) (c : Child) (hD : describes D c = true)
    (abi : c.stated.length = outsAt + 17) (args : Dg)
    (pin : dgAt s.carry 4 = wrapTerms compression (dgAt (nameOf 12 D) 0) args) :
    let base := (mem 0#64).1
    let shape := dgS (stated mem base) 0
    let actual := dgS (stated mem base) (nameWords + instAt)
    ((shape, actual) ≠ (dgAt (nameOf 12 D) 0, args) ∧
      wrapTerms compression shape actual = wrapTerms compression (dgAt (nameOf 12 D) 0) args) ∨
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
    ∃ S : TransparentRun.Streams, IsProof c S ∧
      Forwarded k (childStatement c S) args (dgAt s.carry 0) (recAt mem (mem s.ret).1)
        (spineWord mem (mem s.ret).2) := by
  intro base shape actual
  obtain ⟨checked, terms, _, _, ent, a0, a1, fuel, status, pre, post, outs⟩ :=
    bookFor_sound k compression_real s run region ok
  by_cases eq : (shape, actual) = (dgAt (nameOf 12 D) 0, args)
  · obtain ⟨name, arg⟩ := Prod.mk.inj eq
    refine Or.inr ?_
    rcases checked.proofFor k (D := D) name c hD with collision | ⟨S, proof, selected⟩
    · exact .inl collision
    refine .inr ⟨S, proof, ?_⟩
    have word (i : Nat) (hi : i < outsAt + 17) :
        childStatement c S i = stated mem base (nameWords + i) := by
      have lt : i < c.stated.length := by rw [abi]; exact hi
      have at_i := List.getElem?_eq_getElem lt
      unfold childStatement
      rw [List.getD_eq_getElem?_getD, at_i]
      exact (selected i _ at_i).symm
    have four (i : Nat) (hi : i + 3 < outsAt + 17) :
        dgS (childStatement c S) i = dgS (stated mem base) (nameWords + i) := by
      simp only [dgS, Nat.add_assoc]
      exact Dg.ext (word i (by omega)) (word (i + 1) (by omega))
        (word (i + 2) (by omega)) (word (i + 3) hi)
    refine ⟨(word 0 (by decide)).trans ent, (word 1 (by decide)).trans a0,
      (word 2 (by decide)).trans a1, (word 3 (by decide)).trans fuel, (word 10 (by decide)).trans status,
      (four instAt (by decide)).trans arg, (four preAt (by decide)).trans pre,
      (four settledAt (by decide)).trans post, fun j hj => ?_⟩
    rw [word _ (by omega), ← Nat.add_assoc]
    exact (outs j hj).symm
  · exact .inl ⟨eq, terms.symm.trans pin⟩

end Soundness

#assert_std_axioms copyOutsM_bwp wrapEntry_bwp installed bookFor_sound rvCfgWrap_sound boundWrap_sound
  CheckedChild.proof CheckedChild.proofFor Forwarded.unique registered_child

end PanZk.Zkvm.SolanaSquared.RvCfgWrap
