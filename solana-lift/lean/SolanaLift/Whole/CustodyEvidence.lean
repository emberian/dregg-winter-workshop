-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.CustodyExtraction
import PanZk.Zkvm.HiddenWordRows
import Dsig.Piop.TwistFrobeniusOneHot
import SolanaLift.SolanaSquared.MainnetEvalSettledClaims

/-! # Evidence shared by the opening, the decoded table and the exit

The list may be a common bound on smaller per-draw lists. The wiring
checks and the decoder refer to the same packed words for each member.
Proximity, honest polynomials and the decoder's lane and link checks
remain inputs to these implications. -/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault SolanaLift.LastProof
open SolanaLift.Vault.Clean (SettleInput wordsAt v3StateRoot Settlement)
open PanZk.Zkvm
open PanZk.Zkvm.SolanaSquared (Action Config L2State)
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SemVmLinks
open PanZk.Zkvm.TransparentRun (Streams)
open Dsig.BinField (bin192)
open Dsig.LastProof.Ext (Ext)
open Dsig.LastProof (memWord)
open CustodyOpening (Site Member)

set_option autoImplicit false

variable {P : Type} {R : Room Ext} {c : Check Ext P} {S : Streams} {Q : Asked}
  {x : Site} {ms : List Member}

/-- Local lists can differ between draws. It suffices that their final
polynomials are all represented in one bounded list of honest members. -/
theorem CustodyOpening.Site.listEvidence_of_cover
    (bound : ms.length ≤ CustodyOpening.row.shape.listBound)
    (honest : ∀ m ∈ ms, m.Honest CustodyOpening.row.shape [x.reduced S] none
      (TransparentOpeningVerifier.finalEvalM TransparentOpeningTwRegShape.custodyShape.final) (x.weight S))
    (cover : ∀ η α, ∃ fs, (∀ f ∈ fs, f ∈ ms.map Dsig.Spine.BinPcsMember.trueFinal) ∧
      Dsig.Spine.CWYZ26_AffineBaseFoldSound bin192 CustodyOpening.row.shape (x.paths S η α) fs False) :
    x.ListEvidence S ms := by
  refine ⟨honest, fun η α => ?_⟩
  obtain ⟨fs, sub, _, sound⟩ := cover η α
  refine ⟨by simpa only [List.length_map] using bound, fun clear final => ?_⟩
  obtain ⟨bad, good, hit, count, fibers⟩ := sound clear final
  exact ⟨bad, good, fun rs qs hr hl miss ok =>
    hit rs qs hr hl (fun f hf => miss f (sub f hf)) ok, count, fibers⟩

namespace CustodyExtraction
open Dsig.Verifier.WiringSpec (Wiring runs_holds)

/-- Keep the ledger queries and add just the compression requests in
the traces decoded from the candidate tables. -/
def withTraces (Q : Asked) (ts : List Trace) : Asked :=
  fun a b => Q a b ∨ ∃ t ∈ ts, ∃ r : Dg, t.spongeRel (a.words ++ b.words ++ r.words)

theorem covered_of_member {ts : List Trace} {t : Trace} (ht : t ∈ ts) :
    Covered (withTraces Q ts) t :=
  fun _ _ r h => .inr ⟨t, ht, r, h⟩

/-- Assemble extraction from wiring runs rather than a postulated bit table.
All traces share the layout and offsets, with their own gate and link checks. -/
theorem reads_of_runs {w : Wiring} {e r : Nat} {decode : (Nat → Nat) → Trace}
    (place : Placed R S w e r)
    (runs : ∀ m ∈ ms, x.AllTrue S m → ∀ it ∈ w.plan, ∀ u ∈ w.runs it.kind,
      u.HoldsB (HiddenStatement.tableBits (packed x m)))
    (loc : ∀ m ∈ ms, x.AllTrue S m → AtWords (decode (packed x m)) (packed x m) e r)
    (rows : ∀ m ∈ ms, x.AllTrue S m → Gates (decode (packed x m)))
    (links : ∀ m ∈ ms, x.AllTrue S m → (decode (packed x m)).LinksOk custodyBook) :
    Reads R S (withTraces Q (ms.map fun m => decode (packed x m))) x ms decode := by
  refine fun _ _ => ⟨w, e, r, place, fun m hm ok => ?_⟩
  exact ⟨runs_holds w _ (runs m hm ok), loc m hm ok, rows m hm ok,
    covered_of_member (List.mem_map.mpr ⟨m, hm, rfl⟩), links m hm ok⟩

/-- Reduce the accepted custody statement on the actual candidate tables.
The two counted alternatives remain separate. In the settlement case the
same query set covers the ledger and every candidate trace. -/
theorem reduce_of_runs {stmt : List Nat} {w : Wiring} {e r : Nat} {decode : (Nat → Nat) → Trace}
    (room : CustodyRoom R custodyBookWords)
    (h : LastProofSteps.Whole R.progs R.circuit R.hashing stmt S)
    (site : CustodyOpening.Installed x R)
    (bound : ms.length ≤ CustodyOpening.row.shape.listBound)
    (honest : ∀ m ∈ ms, m.Honest CustodyOpening.row.shape [x.reduced S] none
      (TransparentOpeningVerifier.finalEvalM TransparentOpeningTwRegShape.custodyShape.final) (x.weight S))
    (cover : ∀ η α, ∃ fs, (∀ f ∈ fs, f ∈ ms.map Dsig.Spine.BinPcsMember.trueFinal) ∧
      Dsig.Spine.CWYZ26_AffineBaseFoldSound bin192 CustodyOpening.row.shape (x.paths S η α) fs False)
    (place : Placed R S w e r)
    (runs : ∀ m ∈ ms, x.AllTrue S m → ∀ it ∈ w.plan, ∀ u ∈ w.runs it.kind,
      u.HoldsB (HiddenStatement.tableBits (packed x m)))
    (loc : ∀ m ∈ ms, x.AllTrue S m → AtWords (decode (packed x m)) (packed x m) e r)
    (rows : ∀ m ∈ ms, x.AllTrue S m → Gates (decode (packed x m)))
    (links : ∀ m ∈ ms, x.AllTrue S m → (decode (packed x m)).LinksOk custodyBook) :
    SettledBy HiddenSponge.turbo (withTraces Q (ms.map fun m => decode (packed x m)))
      (keccakPerm 12) (dgIn stmt 4) (dgIn stmt 0) (frameOf stmt) ∨
    x.OpeningSmall S ms ∨ ∃ m ∈ ms, x.BatchSmall S m :=
  reduce room h site (x.listEvidence_of_cover bound honest cover)
    (reads_of_runs place runs loc rows links)

namespace Plain

open SemVmRegionsEmit SemVmRefine SemVmState HiddenBookSound
open HiddenPlacement (Geom Tab entryHost fits_record lg_pow)
open HiddenLayoutWf (wordVars)
open HiddenPointer (hostWord)
open HiddenAligned (AHost)
open HiddenWordRows HiddenWiring
open Dsig.Piop Dsig.Piop.Twist Dsig.Crypto.HiddenRun
open Dsig.Spine (bitsNat lsbBits)
open Dsig.Spine.Tiling (Piece pieceAt tiledView)
open Dsig.Piop.CommRingOps (zero one add)

set_option maxRecDepth 8000
set_option maxHeartbeats 300000

private theorem region_zero : settleSrc.regionId = 0 := by kernel_decide

theorem book_ok : BookOk custodyBook := bookOk_of_ops custodyBook (by kernel_decide)

attribute [local irreducible] custodyBook settleSrc

theorem nodes : NodesDistinct bin192.base 19 := by
  intro i j hi hj h
  have hh := congrArg (fun x : bin192.E => (x.val.getD 0 zero).val) h
  change i % 2^64 = j % 2^64 at hh
  omega

private def Binary (y : bin192.E) : Prop := y = zero ∨ y = one

private theorem binary_sum {α : Type} (as : List α) (f : α → bin192.E) (h : ∀ a, Binary (f a)) :
    Binary (as.foldr (fun a v => add (f a) v) zero) := by
  induction as with
  | nil => exact .inl rfl
  | cons a as ih =>
    rw [List.foldr_cons]
    rcases h a with ha | ha <;> rw [ha]
    · rw [LawfulCommRing.zero_add]; exact ih
    · rcases ih with ih | ih
      · exact .inr (by rw [ih, LawfulCommRing.add_zero])
      · exact .inl (by rw [ih]; exact bin192.char2)

private theorem binary_piece (p : Piece) (f : List Bool → bin192.E) (h : ∀ y, Binary (f y))
    (z : List Bool) : Binary (pieceAt f p z) := by
  induction p generalizing f z with
  | nil => exact h []
  | cons a p ih =>
    obtain ⟨n,c⟩ := a
    cases c <;> rw [pieceAt] <;> split
    · exact ih _ (fun _ => h _) _
    · exact .inl rfl
    · exact ih f h _
    · exact .inl rfl

/-- Even with repeated tiles, each Boolean vertex is a sum of bits in
characteristic two. This justifies the comparison with one in `packed`. -/
private theorem binary_logical (x : Site) (m : Member) (z : List Bool) :
    Binary ((TransparentClosingTiling.layout x.batch).logical (CustodyOpening.bits m) z) := by
  have bit (y : List Bool) : Binary (CustodyOpening.bits m y) := by
    unfold CustodyOpening.bits Dsig.Spine.committedBitTable Dsig.Category.bit
    split
    · exact .inr rfl
    · exact .inl rfl
  rw [Dsig.Verifier.ClaimBatchSpec.Shape.logical]
  split
  · refine binary_sum _ _ fun s => ?_
    split
    · unfold tiledView
      exact binary_sum _ _ fun _ => binary_piece _ _ (fun _ => bit _) _
    · exact .inl rfl
  · exact bit _

private theorem indices (n y : Nat) : (List.range n).map y.testBit = lsbBits n y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, lsbBits, Nat.testBit_zero, ← ih]
    exact congrArg (List.cons _) (List.map_congr_left fun i _ => Nat.testBit_succ _ i)

private theorem unpack (f : Nat → Bool) (b : Nat) (hb : b < 64) :
    (bitsNat ((List.range 64).map f)).testBit b = f b := by
  have h := Dsig.Spine.BinPcsVerifyEval.lsbBits_bitsNat ((List.range 64).map f)
  rw [List.length_map, List.length_range, ← indices] at h
  have e := congrArg (fun xs => xs[b]?) h
  simpa only [List.getElem?_map, List.getElem?_range hb, Option.map_some, Option.some.injEq] using e

theorem packed_bit (x : Site) (m : Member) (y : Nat) :
    PointerLink.One.bits (packed x m) y =
      (TransparentClosingTiling.layout x.batch).logical (CustodyOpening.bits m) (lsbBits x.batch.claimVars y) := by
  unfold PointerLink.One.bits packed
  dsimp only
  rw [unpack _ _ (Nat.mod_lt _ (by decide)), show y / 64 * 64 + y % 64 = y by omega, indices]
  have hz : (zero : bin192.E) ≠ one := LawfulIntegralDomain.zero_ne_one
  rcases binary_logical x m (lsbBits x.batch.claimVars y) with h | h <;> simp [h, bitVal, hz]

/-- The clear verifier's terminal oracle sees precisely the evaluations
exported to the closing batch, on a single packed table. -/
def answers (W : Nat → Nat) (pt : List bin192.E) (v : bin192.E) : Bool :=
  decide (mle (PointerLink.One.bits W) pt = v)

theorem exported {m : Member} (h : x.AllTrue S m) :
    ∀ c ∈ x.exported S, answers (packed x m) c.1 c.2 = true := by
  intro c hc
  have e := h c hc
  rw [Dsig.Spine.Claim.Holds, Dsig.Spine.ClaimBatch.mle_eq_twist] at e
  have len : c.1.length = x.batch.claimVars :=
    TransparentClosingBatch.claims_length (F := bin192) (S := S) x.batch c hc
  rw [len] at e
  exact decide_eq_true ((congrArg (fun tab => mle tab c.1) (funext (packed_bit x m))).trans e)

theorem packed_lt (x : Site) (m : Member) (j : Nat) : packed x m j < 2^64 := by
  unfold packed
  dsimp only
  apply Nat.lt_of_lt_of_eq (Dsig.Spine.bitsNat_lt _)
  rw [List.length_map, List.length_range]

/-- Lane zero starts at the segment base. No other lane contributes
to a word of its record. -/
theorem lane_zero (n : Nat) (h : AHost) {j : Nat} (hj : j < 2^h.wv) :
    hostWord n h j 0 = hostWord n h 0 0 + j := by
  simp only [hostWord, Nat.mod_eq_of_lt hj, Nat.zero_mod, Nat.zero_add]
  exact Nat.add_comm _ _

structure Layout where
  geom : Geom
  rootLv : Nat
  rest : List (Option Nat)
  spongeLg : Nat
  wire : Wiring
  blocks : Dsig.Verifier.WiringCover.Layout

namespace Layout

variable (d : Layout)

def shape : Shape := { lvs := some d.rootLv :: d.rest, root := 0, obl := false,
                       spongeLg := d.spongeLg, stateAbi := some custodyAbi }

noncomputable def decode := readTrace d.geom custodyBook d.shape

def entry : AHost := ⟨0, lg (stateEntryNumWords custodyAbi false), d.geom.arena.esel, []⟩

def first : AHost := ⟨d.rootLv, wordVars (SemReg.compile settleSrc), d.geom.sel settleSrc, []⟩

def e := hostWord d.geom.nv d.entry 0 0
def r := hostWord d.geom.nv d.first 0 0

theorem atWords (W : Nat → Nat) : AtWords (d.decode W) W d.e d.r := by
  constructor
  · intro j hj
    change HiddenStatement.read W (hostWord d.geom.nv d.entry j 0) = _
    rw [lane_zero _ _ (Nat.lt_of_lt_of_le hj (le_two_pow_lg _))]
    rfl
  · let lane := fun j => HiddenStatement.read W (hostWord d.geom.nv d.first j 0)
    have hs : srcTab (d.decode W).tabs (d.decode W).root = some (readTab d.geom W settleSrc d.rootLv) := by
      change srcTab (readTabs d.geom W custodyBook.srcs (some d.rootLv :: d.rest)) 0 = _
      rw [custodyBook_srcs]
      change ((readTab d.geom W settleSrc d.rootLv ::
        readTabs d.geom W (closedSrcs ++ [close3Src, recordSrc, outSrc, nodeSrc, leafSrc]) d.rest).find?
          (fun t => t.1.regionId == 0)) = _
      rw [List.find?_cons]
      simp only [readTab, region_zero, beq_self_eq_true]
    have fst : ∃ rest, (readTab d.geom W settleSrc d.rootLv).2 = lane :: rest := by
      have len : 2^d.rootLv = (2^d.rootLv - 1) + 1 := by have := Nat.two_pow_pos d.rootLv; omega
      unfold readTab
      rw [len, List.range_succ_eq_map, List.map_cons]
      exact ⟨_, rfl⟩
    obtain ⟨rest, hr⟩ := fst
    refine ⟨lane, rest, hs.trans (congrArg some (Prod.ext rfl hr)), fun j hj => ?_⟩
    have src : settleSrc ∈ custodyBook.srcs := by rw [custodyBook_srcs]; exact List.mem_cons_self
    have fit : j < 2^d.first.wv := fits_record (book_ok.fits _ src).2 j hj
    unfold lane
    rw [lane_zero _ _ fit]
    rfl

/-- The plain regions batch has one entry followed by the active regions.
The Keccak segments in the plain layout contain only inputs and outputs. -/
def laneRegion (t : Tab) : HiddenRowAlgebra.Region :=
  ⟨⟨lg t.2.length, wordVars (SemReg.compile t.1), d.geom.sel t.1, []⟩,
    (SemReg.compile t.1).circuit.andRows⟩

noncomputable def regions (W : Nat → Nat) : List HiddenRowAlgebra.Region :=
  ⟨d.entry, (stateEntryCircuit custodyAbi false).andRows⟩ :: (d.decode W).tabs.map d.laneRegion

theorem lane_word {W : Nat → Nat} (t : Tab) (ht : t ∈ (d.decode W).tabs)
    (u : Nat) (hu : u < t.2.length) :
    t.2[u] = HiddenWordBits.words d.geom.nv (d.laneRegion t).h W u := by
  obtain ⟨src, _, lv, rfl⟩ := mem_readTabs ht
  simp only [readTab, List.getElem_map, List.getElem_range, laneRegion, List.length_map,
    List.length_range, lg_pow]
  rfl

theorem sources {W : Nat → Nat} (t : Tab) (ht : t ∈ (d.decode W).tabs) : t.1 ∈ custodyBook.srcs := by
  obtain ⟨_, hs, _, rfl⟩ := mem_readTabs ht
  exact hs

/-- Record widths and lane exponents can be checked before any table
is opened. Inactive regions do not contribute a part. -/
def sizes : List (Nat × Nat) :=
  (custodyBook.srcs.zip d.shape.lvs).filterMap fun sl =>
    sl.2.map fun lv => ((SemReg.compile sl.1).record.length, lv)

def widths (a : List (Nat × Nat)) (w : Nat) : List Nat :=
  (a.filter fun t => t.1 = w).map Prod.snd

private theorem sizes_eq (W : Nat → Nat) :
    ((d.decode W).tabs.map fun t => ((SemReg.compile t.1).record.length, lg t.2.length)) = d.sizes := by
  change ((readTabs d.geom W custodyBook.srcs d.shape.lvs).map _) = _
  simp only [readTabs, sizes, List.map_filterMap, Option.map_map, Function.comp_def,
    readTab, List.length_map, List.length_range, lg_pow]

private theorem widths_eq (ts : List Tab) (w : Nat) :
    widths (ts.map fun t => ((SemReg.compile t.1).record.length, lg t.2.length)) w = execWs ts w := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [widths, execWs, execParts, List.map_cons, List.filter_cons] at ih ⊢
    split <;> simp only [List.map_cons, ih]

def geometry : Bool :=
  (d.sizes.all fun p => decide (PointerLink.entryVarsOf (widths d.sizes p.1) ≤ 32)) &&
  decide (1 ≤ d.geom.arena.logK ∧ d.geom.arena.logK ≤ 33 ∧ 1 ≤ d.spongeLg ∧ d.spongeLg ≤ 32 ∧
    d.geom.hash.tv = 10 + d.spongeLg ∧ d.geom.hash.stride = 4 ∧
    d.geom.hash.cols = (List.range 12).map (64 * ·))

theorem fits (hg : d.geometry = true) (W : Nat → Nat) : ShapeOk d.geom (d.decode W) := by
  simp only [geometry, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hg
  obtain ⟨ok,lo,hi,lg1,lg2,tv,stride,cols⟩ := hg
  constructor
  · intro w _ active
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ active
    obtain ⟨mem, eq⟩ := List.mem_filter.mp ht
    have hp : ((SemReg.compile t.1).record.length, lg t.2.length) ∈ d.sizes := by
      rw [← d.sizes_eq W]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    have h := ok _ hp
    simp only [decide_eq_true_eq] at eq
    simp only [eq, ← d.sizes_eq W, widths_eq] at h
    exact h
  · intro _
    rw [HiddenPlacement.entryVarsOf_one]
    exact ⟨lo, Nat.max_le.mpr ⟨by decide, by omega⟩⟩
  · intro _
    change d.geom.hash.cols.length = 12 ∧ 6 + d.geom.hash.stride + d.spongeLg ≤ d.geom.hash.tv ∧
      1 ≤ d.spongeLg ∧ PointerLink.entryVarsOf [d.spongeLg] ≤ 32
    rw [cols, List.length_map, List.length_range, HiddenPlacement.entryVarsOf_one]
    exact ⟨rfl, by omega, lg1, Nat.max_le.mpr ⟨by decide, lg2⟩⟩

/-- The same offsets must occur in the wiring and the decoder. The hash
segment is the transparent 16-word slot with twelve contiguous I/O words. -/
def valid (R : Room Ext) (S : Streams) (x : Site) : Bool :=
  d.geometry && decide (d.geom.nv = x.batch.claimVars ∧ d.wire.bitVars = d.geom.nv ∧
    d.blocks.bitVars = d.wire.bitVars ∧ d.blocks.ok ∧ d.wire.ok) &&
  d.wire.fixedWords.contains (d.e + entryWEn, (BitVec.allOnes 64).toNat) &&
  ((List.range 39).all fun i =>
    if i ∈ SolanaSquared.Fold.varying 39 then
      R.circuit.wiring.any fun p => p.1 == i &&
        d.wire.fixedWords.contains (d.e + SolanaSquared.Fold.entryWord 4 i, (S 0 p.2).toNat)
    else d.wire.fixedWords.contains (d.e + SolanaSquared.Fold.entryWord 4 i, (S 0 (R.circuit.header + i)).toNat)) &&
  (((stateEntryRecord custodyAbi false).zip (SemReg.compile settleSrc).record).all fun p =>
    d.wire.wordCopies.contains (d.e + p.1, d.r + p.2))

theorem placed (hv : d.valid R S x = true) :
    Placed R S d.wire d.e d.r ∧ d.wire.ok ∧ d.blocks.ok ∧ d.blocks.bitVars = d.wire.bitVars := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    List.all_eq_true, List.mem_range] at hv
  obtain ⟨⟨⟨⟨_, _, _, eq, blocks, wire⟩, en⟩, pins⟩, copies⟩ := hv
  refine ⟨⟨en, fun i hi h => ?_, fun i h => ?_, copies⟩, wire, blocks, eq⟩
  · simpa only [ite_eq_right h, List.contains_iff_mem] using pins i hi
  · have pin := pins i (List.mem_range.mp (List.mem_filter.mp h).1)
    rw [ite_eq_left h, List.any_eq_true] at pin
    obtain ⟨⟨k,j⟩, hj, hp⟩ := pin
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hp
    exact ⟨j, hp.1 ▸ hj, hp.2⟩

/-- In the plain verifier the word, wiring and link checks are clear
runs. These thresholds count ordinary challenges, without a mask bank
or an extra product challenge. -/
noncomputable def bound (W : Nat → Nat) : Nat :=
  max (linkBound bin192.E d.geom custodyBook (d.decode W))
    (max (wiringBound d.wire) (wordBound (d.regions W)))

abbrev Runs := List (Co bin192.E (List bin192.E))

def containsRuns (W : Nat → Nat) (cs : Runs) : Prop :=
  BookRuns cs bin192.base d.geom custodyBook (d.decode W) ∧
  IsRun cs (wiringProg d.wire d.blocks) (wiringCoins d.wire d.blocks) ∧
  IsRun cs (wordRowsProg bin192.base d.geom.nv (d.regions W)) (wordCoins (d.regions W))

open HiddenPointer (PLay pointerProg)
open HiddenPlacement (adjLay alignedLay)
open HiddenLayoutWf (execLay arenaLay hashLay)
open HiddenAligned (alignedProg)
open HiddenAdjacent (adjProg)

/-- Only the program and its clear coins are read. There is no masking
block in a plain execution. -/
private def clearRun (p : VProg bin192.E (List bin192.E)) (n : Nat) : Co bin192.E (List bin192.E) :=
  ⟨p, n, ⟨0, 0, 0⟩⟩

private def ptr (L : PLay) := clearRun (pointerProg L bin192.base) (L.coins (R := bin192.E))

/-- Make the finite list of checks directly from the decoder, including
an execution lookup for each active target width. -/
noncomputable def schedule (W : Nat → Nat) : Runs := by
  classical
  let g := d.geom
  let T := d.decode W
  let adj := adjLay g custodyBook T
  let al := alignedLay g T
  exact ((((clearRun (wiringProg d.wire d.blocks) (wiringCoins d.wire d.blocks) ::
    clearRun (wordRowsProg bin192.base g.nv (d.regions W)) (wordCoins (d.regions W)) ::
    (((execWidths T).filter fun w => !(execParts T.tabs w).isEmpty).map fun w =>
      ptr (execLay g.sem (g.execP w) T.tabs w))) ++
    (if (arenaLink T).hosts ≠ [] then [ptr (arenaLay g.sem g.arena g.arenaP T)] else [])) ++
    (if (hashLink T).hosts ≠ [] then [ptr (hashLay g.sem g.hash g.hashP T)] else [])) ++
    (if ∃ t ∈ T.tabs, regionLinks custodyBook T t ≠ [] then
      [clearRun (adjProg bin192.base adj) adj.coins] else [])) ++
    (if ∃ t ∈ T.tabs, ∃ p ∈ (SemReg.compile t.1).alignedPorts, ¬ isPerm p then
      [clearRun (alignedProg bin192.base al) al.coins] else [])

private theorem present {cs : Runs} {p : VProg bin192.E (List bin192.E)} {n : Nat}
    (h : clearRun p n ∈ cs) : IsRun cs p n := by
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem h
  exact ⟨i, hi, congrArg Co.prog e, congrArg Co.n e⟩

theorem scheduled (W : Nat → Nat) : d.containsRuns W (d.schedule W) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro w active target
    apply present
    simp only [schedule, List.mem_append, List.mem_cons]
    have hw := width_mem (d.decode W) w active
    have hm : w ∈ (execWidths (d.decode W)).filter fun q => !(execParts (d.decode W).tabs q).isEmpty :=
      List.mem_filter.mpr ⟨hw, by simp [target]⟩
    exact .inl (.inl (.inl (.inl (.inr (.inr (List.mem_map.mpr ⟨w, hm, rfl⟩))))))
  · intro h
    apply present
    simp only [schedule, List.mem_append, ite_eq_left h]
    exact .inl (.inl (.inl (.inr List.mem_cons_self)))
  · intro h
    apply present
    simp only [schedule, List.mem_append, ite_eq_left h]
    exact .inl (.inl (.inr List.mem_cons_self))
  · intro h
    apply present
    simp only [schedule, List.mem_append, ite_eq_left h]
    exact .inl (.inr List.mem_cons_self)
  · intro h
    apply present
    simp only [schedule, List.mem_append, ite_eq_left h]
    exact .inr List.mem_cons_self
  · apply present
    simp only [schedule, List.mem_append]
    exact .inl (.inl (.inl (.inl List.mem_cons_self)))
  · apply present
    simp only [schedule, List.mem_append]
    exact .inl (.inl (.inl (.inl (List.mem_cons_of_mem _ List.mem_cons_self))))

def frequent (W : Nat → Nat) (cs : Runs) : Prop :=
  ∀ i (hi : i < cs.length), ∃ msg,
    d.bound W * bin192.elems.length ^ cs[i].n <
      ((tuples bin192.elems cs[i].n).filter (clearAccepts (answers W) cs[i].prog msg)).length *
        bin192.elems.length

variable {d} {W : Nat → Nat} {cs : Runs}

private theorem force {X : Nat} {P : Prop} (many : d.frequent W cs) (le : X ≤ d.bound W)
    (checked : SemVmLinks.Checked bin192.elems (answers W) cs X P) : P := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i, hi, small⟩ := checked bad
  obtain ⟨msg, h⟩ := many i hi
  exact Nat.not_lt_of_ge (Nat.le_trans (small msg) (Nat.mul_le_mul_right _ le)) h

theorem wiring (hv : d.valid R S x = true) (runs : d.containsRuns W cs) (many : d.frequent W cs) :
    d.wire.Holds (HiddenStatement.tableBits W) := by
  obtain ⟨_, hw, hl, hb⟩ := d.placed hv
  refine force many (X := wiringBound d.wire) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    (HiddenRows.of_run runs.2.1 fun bad msg => ?_)
  exact wiringProg_bound bin192.char2 bin192.elems bin192.nodup_elems d.wire hw d.blocks hl hb
    (HiddenStatement.tableBits W) bad (answers W) (fun _ _ => of_decide_eq_true) msg

theorem links {m : Member} (fit : ShapeOk d.geom (d.decode (packed x m)))
    (runs : d.containsRuns (packed x m) cs) (many : d.frequent (packed x m) cs) :
    (d.decode (packed x m)).LinksOk custodyBook := by
  have hp := placed_read d.geom custodyBook d.shape (packed x m) (packed_lt x m) book_ok.ids fit
  have ids := (readTabs_ids d.geom (packed x m) custodyBook.srcs d.shape.lvs).nodup book_ok.ids
  have h := placed_link_runs bin192.elems bin192.nodup_elems bin192.char2 custodyBook book_ok d.geom
    _ _ hp (d.sources (W := packed x m)) ids fit (answers (packed x m)) (fun _ _ => of_decide_eq_true)
    bin192.base (by decide) (by decide) nodes cs runs.1
  exact force many (X := linkBound bin192.E d.geom custodyBook _) (Nat.le_max_left _ _) (fun bad => h.ok_or_sound.resolve_left bad)

theorem andRows (runs : d.containsRuns W cs) (many : d.frequent W cs) :
    (stateEntryCircuit custodyAbi false).Sat (d.decode W).entry ∧
    ∀ l ∈ tableLanes (d.decode W).tabs, ∀ a ∈ (SemReg.compile l.1).circuit.andRows, a.Sat l.2 := by
  have rows := rows_checked bin192.elems bin192.nodup_elems bin192.char2 bin192.base
    (by decide) (by decide) (nodes_mono nodes (by decide)) d.geom.nv (d.regions W) W (answers W)
    (fun _ _ => of_decide_eq_true) cs runs.2.2 (Nat.le_refl _)
  have le : wordBound (d.regions W) ≤ d.bound W :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  refine ⟨⟨fun a ha => force many le (rows (stateEntryCircuit custodyAbi false) d.entry
    List.mem_cons_self 0 (Nat.two_pow_pos _) a ha), fun _ h => nomatch h⟩, ?_⟩
  intro l hl a ha
  obtain ⟨t, ht, u, hu, rfl⟩ := mem_tableLanes.mp hl
  change a.Sat t.2[u]
  rw [d.lane_word t ht u hu]
  exact force many le (rows (SemReg.compile t.1).circuit (d.laneRegion t).h
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,ht,rfl⟩)) u
      (Nat.lt_of_lt_of_le hu (le_two_pow_lg _)) a ha)

end Layout

/-- Disclosed auxiliary values can be checked without an assumption on
a Keccak sum-check or on the integer multiplication protocol. -/
def checkMul (w : Nat → Word) (r : WordCompile.IntMul64Row) : Bool :=
  let v := (r.lhs.eval w).toNat * (r.rhs.eval w).toNat
  (r.lo.eval w).toNat == v % 2^64 && (r.hi.eval w).toNat == v / 2^64

def checkHash (io : List Word) : Bool :=
  if io.length = 50 then
    (List.range 25).all fun i =>
      io.getD (25 + i) 0 == keccakPRounds 12 12 (fun j => if j < 25 then io.getD j 0 else 0) i
  else
    io.length == 12 && (List.range 4).all fun j =>
      io.getD (8 + j) 0 == keccakPRounds 12 12 (sponge64InitState 0x1f fun i => io.getD i 0) j

def replay (T : Trace) : Bool :=
  ((List.range (2 ^ T.spongeLg)).all fun i => checkHash (spongeRec T i)) &&
    T.tabs.all fun t => t.2.all fun w =>
      ((SemReg.compile t.1).circuit.mulRows.all (checkMul w)) &&
      (SemReg.compile t.1).alignedPorts.all fun p => checkHash (p.vals.map w)

theorem checkMul_sound {w : Nat → Word} {r : WordCompile.IntMul64Row} (ok : checkMul w r = true) :
    r.Sat w := by
  simp only [checkMul, Bool.and_eq_true, beq_iff_eq] at ok
  rw [WordCompile.IntMul64Row.Sat, ok.1, ok.2, Nat.mod_add_div]

theorem checkHash_sound {io : List Word} (ok : checkHash io = true) :
    SpongeReal 12 0x1f io ∨ PermReal 12 io := by
  unfold checkHash at ok
  split at ok
  · exact .inr ⟨‹_›, fun i hi => eq_of_beq (List.all_eq_true.mp ok _ (List.mem_range.mpr hi))⟩
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at ok
    exact .inl ok

/-- Companions need no second hash test. The aligned link identifies
their records with the already checked words of the corresponding lane. -/
theorem replay_sound {T : Trace} (ok : replay T = true) (link : T.LinksOk custodyBook) :
    (∀ l ∈ tableLanes T.tabs, ∀ r ∈ (SemReg.compile l.1).circuit.mulRows, r.Sat l.2) ∧
    ∀ io, T.spongeRel io → SpongeReal 12 0x1f io ∨ PermReal 12 io := by
  simp only [replay, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ok
  constructor
  · intro l hl r hr
    obtain ⟨t,ht,u,hu,rfl⟩ := mem_tableLanes.mp hl
    exact checkMul_sound ((ok.2 t ht _ (List.getElem_mem hu)).1 r hr)
  · rintro io (⟨i, hi, rfl⟩ | ⟨t, ht, p, hp, hn, i, hi, rfl⟩ | ⟨t, ht, p, hp, _, w, hw, rfl⟩)
    · exact checkHash_sound (ok.1 i hi)
    · have same : p.vals.map t.2[i] = compRec T t.1 p i :=
        (aligned_gives_AlignedFact T link.aligned).2.2 t ht i hi p hp hn
      rw [← same]
      exact checkHash_sound ((ok.2 t ht _ (List.getElem_mem hi)).2 p hp)
    · exact checkHash_sound ((ok.2 t ht w hw).2 p hp)

namespace Layout
variable {d : Layout} {W : Nat → Nat} {cs : Runs}

theorem gates (runs : d.containsRuns W cs) (many : d.frequent W cs)
    (ok : replay (d.decode W) = true) (link : (d.decode W).LinksOk custodyBook) : Gates (d.decode W) := by
  obtain ⟨en, rows⟩ := andRows runs many
  obtain ⟨mul, hashes⟩ := replay_sound ok link
  refine ⟨rfl, rfl, en, fun l hl => ⟨?_, rows l hl, mul l hl⟩, hashes⟩
  obtain ⟨t, ht, _, _, rfl⟩ := mem_tableLanes.mp hl
  exact d.sources t ht

/-- The remaining [PROOF-EXTRACTION] assumption for the binary proof.
For each candidate agreeing with the actual exports, the corresponding
clear programs accept above their soundness thresholds, and its auxiliary
products and Keccak records pass replay. One accepting draw alone does
not establish these counts. -/
def ProofExtraction (d : Layout) (R : Room Ext) (S : Streams) (x : Site) (ms : List Member) : Prop :=
  (∀ prog ∈ R.progs, TransparentRun.accepts prog S) →
  (∀ m ∈ ms, (∀ c ∈ x.exported S, answers (packed x m) c.1 c.2 = true) →
    let W := packed x m
    replay (d.decode W) = true ∧ d.frequent W (d.schedule W))

/-- For a complete prover, it suffices to check the size of the common
bound and success on each clear tape. No acceptance fraction is assumed. -/
theorem frequent_of_complete (d : Layout) (W : Nat → Nat) (cs : Runs)
    (small : d.bound W < bin192.elems.length)
    (all : ∀ c ∈ cs, ∃ msg, ∀ u ∈ tuples bin192.elems c.n,
      clearAccepts (answers W) c.prog msg u = true) : d.frequent W cs := by
  intro i hi
  obtain ⟨msg, ok⟩ := all _ (List.getElem_mem hi)
  refine ⟨msg, ?_⟩
  rw [List.filter_eq_self.mpr ok, FrobOneHot.tuples_card, Nat.mul_comm _ bin192.elems.length]
  exact Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) small))

/-- A complete strategy for the scheduled clear programs is one way to
supply extraction if the auxiliary words are disclosed. It need only work
on the candidates which answer every exported claim correctly. -/
theorem extraction_of_complete (d : Layout)
    (complete : ∀ m ∈ ms, x.AllTrue S m →
      let W := packed x m
      replay (d.decode W) = true ∧ d.bound W < bin192.elems.length ∧
      ∀ c ∈ d.schedule W, ∃ msg, ∀ u ∈ tuples bin192.elems c.n,
        clearAccepts (answers W) c.prog msg u = true) : d.ProofExtraction R S x ms := by
  intro _ m hm ok
  have trueClaims : x.AllTrue S m := by
    intro c hc
    have e := of_decide_eq_true (ok c hc)
    rw [Dsig.Spine.Claim.Holds, Dsig.Spine.ClaimBatch.mle_eq_twist]
    have len : c.1.length = x.batch.claimVars :=
      TransparentClosingBatch.claims_length (F := bin192) (S := S) x.batch c hc
    rw [len]
    exact (congrArg (fun tab => mle tab c.1) (funext (packed_bit x m))).symm.trans e
  obtain ⟨aux, small, all⟩ := complete m hm trueClaims
  exact ⟨aux, frequent_of_complete _ _ _ small all⟩

noncomputable def queries (d : Layout) (Q : Asked) (x : Site) (ms : List Member) : Asked :=
  withTraces Q (ms.map fun m => d.decode (packed x m))

theorem reads (hv : d.valid R S x = true)
    (extract : d.ProofExtraction R S x ms) :
    Reads R S (d.queries Q x ms) x ms d.decode := by
  refine fun accepts _ => ⟨d.wire, d.e, d.r, (d.placed hv).1, fun m hm truth => ?_⟩
  obtain ⟨aux, many⟩ := extract accepts m hm (exported truth)
  have runs := d.scheduled (packed x m)
  have hg := hv
  simp only [valid, Bool.and_eq_true] at hg
  have link := links (d.fits hg.1.1.1.1 _) runs many
  exact ⟨wiring hv runs many, d.atWords _, gates runs many aux link,
    covered_of_member (List.mem_map.mpr ⟨m,hm,rfl⟩), link⟩

end Layout

#assert_std_axioms book_ok nodes packed_lt packed_bit exported lane_zero
  Layout.atWords Layout.fits Layout.sources Layout.lane_word Layout.placed Layout.wiring Layout.links
  Layout.scheduled Layout.frequent_of_complete Layout.extraction_of_complete
  Layout.andRows checkMul_sound checkHash_sound replay_sound Layout.gates Layout.reads
#print axioms Layout.reads
end Plain

end CustodyExtraction

variable {H : Comp} {π : Permutation} {p : Plan} {I state : Bytes} {base : UInt64}
  {r : Past_} {program vault receipt : Dg}

/-- With both outer errors excluded, failure to realize this frame
is a groundless acceptance of this very table. -/
theorem MultiEvidence.groundless_of_unrealized (e : MultiEvidence R c p I state base)
    (room : CustodyRoom R custodyBookWords) (same : ReceiptAt (r.before receipt) state base)
    (s : Settlement program r vault receipt) (luck : ¬ c.Unlucky R) (intact : ¬ e.view.Broke)
    (missing : ¬ SettledBy H Q π (dgIn c.stmt 4) (dgIn c.stmt 0) (frameOf c.stmt)) :
    c.Groundless H Q π R := by
  rcases e.settled_run room same s with run | u | b
  · exact ⟨run.accepted, missing⟩
  · exact (luck u).elim
  · exact (intact b).elim

/-- The claim index refers to the same exit in the tree and in the
concatenated payouts of the ledger actions. -/
theorem paidAt_of_verified {u : GuestMem} {j : Nat} {v : Dg}
    {es : List Crossing} {acts : List (Action Seal)}
    (paid : acts.flatMap exitsOf = es.map (fun x => x.pays H))
    (verified : Clean.ExitPath.Verified keccakF24 v (exitRoot keccakF24 v (es.map exitLeaf))
      es.length (Clean.ClaimPath.index u j) (Clean.ClaimPath.shown u j) (Clean.ClaimPath.sibling u j)) :
    PaidAt H u j v es acts := by
  rcases Clean.ExitPath.verified_member verified (by simp) with shown | hit
  · rw [List.getElem?_map] at shown
    obtain ⟨y, hy, eq⟩ := Option.map_eq_some_iff.mp shown
    exact .inl ⟨y, hy, eq, by rw [paid, List.getElem?_map, hy]; rfl⟩
  · exact .inr hit

variable {ι M : Type} {d : Deployment Ext ι M} {cfg : Config}

/-- Recover the actions when the verifier, book and inbox alternatives
have been excluded for the receipt in question. -/
theorem settled_actions (a : CleanAssumes d) (hr : r ∈ d.setup.runs) (req : SettleInput r vault receipt)
    (e : MultiEvidence R c p I state base) (room : CustodyRoom R custodyBookWords) (same : ReceiptAt (r.before receipt) state base)
    (bc : BookCfg H Q cfg) {st : L2State} (g : Good st) (w : StateIn H Q st) (ri : RootIn H Q st)
    (under : rootIs (rootOf H st) (wordsAt (r.before vault) v3StateRoot))
    (own : List Record) (before : Dg) (few : own.length < 2 ^ 64)
    (chained : (frameOf c.stmt).inbox = if own = [] then Dg.zero else linked keccakF24 before own)
    (consumed : (frameOf c.stmt).consumedTo = w64 st.inbox + w64 own.length)
    (queue : ∀ j (hj : j < own.length), cfg.deposits[st.inbox + j]? = some (depositOf H own[j]))
    (luck : ¬ c.Unlucky R) (intact : ¬ e.view.Broke) (realized : ¬ c.Groundless H Q π R)
    (binding : ¬ Broken H Q) (prefixOk : ¬ PrefixConflict H (frameOf c.stmt) st.inbox before own) :
      ∃ (inst : Dg) (here : Word × Word × Word) (ds es : List Crossing) (acts : List (Action Seal)) (st' : L2State),
        SettledActions H Q π cfg c.stmt (wordsAt (r.after vault) v3StateRoot) st own inst here ds es acts st' := by
  have batch := settled_ledger (π := π) a hr req e room same bc g w ri under own before few chained consumed queue
  exact ((((batch.resolve_left luck).resolve_left intact).resolve_left realized).resolve_left binding).resolve_left prefixOk

#assert_std_axioms CustodyOpening.Site.listEvidence_of_cover CustodyExtraction.covered_of_member
  CustodyExtraction.reads_of_runs CustodyExtraction.reduce_of_runs
  MultiEvidence.groundless_of_unrealized paidAt_of_verified settled_actions

end SolanaLift.SolanaSquared.Whole
