-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleResidualSound
import PanZk.Zkvm.TransparentLinksLowered

/-! # The emitted pointer-link program in the recursive child verifier

`standard::verify_child` installs a `LinkReplay` after the two Keccak claims.
Its three exports precede the unification of the five claims. Here the
same program is used in the held verifier of an individual child and in
that of a pool member. The caller supplies the tape binding and Keccak
part. The reduction replaces the link *acceptance* check in child
extraction by satisfaction of the emitted template and input equations.
-/
namespace PanZk.Zkvm.CycleLinkRows

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open PanZk.Zkvm.TransparentSheetpan PanZk.Zkvm.TransparentLinks
open PanZk.Zkvm.TransparentLinksSound
open PanZk.Zkvm.TransparentLinksLowered (progOf)
open PanZk.Zkvm.CycleSound PanZk.Zkvm.CyclePool PanZk.Zkvm.LineFold
open PanZk.Zkvm.CycleBase (ι)
open Dsig.Piop.PointerLink Dsig.BinField PanZk.Zkvm.CycleCounter
set_option autoImplicit false

/-- The piece written by `TransparentSheetpanEmit.emit`, together with the
cell and word equations of the replay. `S 2` is the exports stream. -/
def rows (L : Link) (S : Streams) : Prop :=
  ∃ seg : Nat → Dsig.Sheetpan.Seg,
    ((tmpl (progOf L)).piece []).Holds dec seg ∧
    (∀ x ∈ (lower (progOf L)).inputs.toList,
      cellVal (seg 0) x.1 = extAt (F := bin320) S x.2.1 x.2.2) ∧
    ∀ x ∈ (lower (progOf L)).words.toList, S x.1 x.2.1 = x.2.2

/-- A scalar segment with the low five limbs of each field slot, three
zero tail words, and the replayed input cells is a witness for the
emitted piece. The flat slot test covers even the last partial lane. -/
theorem of_segment (L : Link) (S : Streams) (w : Dsig.Sheetpan.Seg)
    (hr : ∀ r ∈ (lower (progOf L)).rows.toList, r.Holds dec 6 w)
    (tail : ∀ i < 2 ^ laneVars (lower (progOf L)) * 64, ∀ k, 5 ≤ k → k < 8 → w (i * 8 + k) = 0)
    (hin : ∀ x ∈ (lower (progOf L)).inputs.toList,
      cellVal w x.1 = extAt (F := bin320) S x.2.1 x.2.2)
    (hw : ∀ x ∈ (lower (progOf L)).words.toList, S x.1 x.2.1 = x.2.2) : rows L S := by
  refine ⟨fun _ => w, ?_, hin, hw⟩
  rw [tmpl_piece]
  constructor
  · intro reg hreg
    simp [Dsig.Sheetpan.Piece.regions] at hreg
    subst reg
    refine ⟨hr, ?_⟩
    intro l s _ hl hs _ k lo hi
    change l < 2 ^ laneVars (lower (progOf L)) at hl
    change s < 64 at hs
    exact tail (l * 64 + s) (by omega) k lo hi
  · simp [Dsig.Sheetpan.Piece.links]

def model (L : Link) (S : Streams) : Prop :=
  One.V.Accepts (shapeOf L) (proverOf S L {}) (TransparentVm.node (F := bin320)) (chalOf S L {}) ∧
    ExportsClaims S 0 (claimsOf L (proverOf S L {}) (chalOf S L {}))

/-- The indexed, separate-batch link shapes used by the cycle have one
part and one host (`TransparentLinksSoundShapes.tuple_13_7_one` and
`tuple_14_8_one`). The model checks the same prover words and draws. -/
theorem rows_model {L : Link} {S : Streams} {p : Part} {h : Host}
    (shape : OneShape L p h) (r : rows L S) : model L S := by
  obtain ⟨seg, piece, inputs, words⟩ := r
  rw [tmpl_piece] at piece
  have reg := piece.1 (region (progOf L)) (by simp [Dsig.Sheetpan.Piece.regions])
  exact verify_refines shape S {} rfl 0 (region_sound _ S (seg 0) reg inputs words)

/-- The three lookup claims as `LinkReplay::claims` and `prepare_link`
read them. Each exported coordinate occupies six words. Take the low
coordinates and lift them using the actual segment selector. -/
def readClaim (L : Link) (S : Streams) (slot : Nat) (s : TransparentLinks.Seg) : List E × E :=
  let atIndex := fun j => extAt (F := bin320) S 2 (6 * (slot * (L.bitVars + 1) + j))
  ((List.range s.vars).map atIndex ++ One.bitsPt s.sel (L.bitVars - s.vars), atIndex L.bitVars)

def lookupClaims (L : Link) (S : Streams) : List (List E × E) :=
  let host := L.hosts.headD default
  [readClaim L S 0 (L.parts.headD default).seg, readClaim L S 1 host.seg, readClaim L S 2 host.ptrSeg]

variable {A H O Pf : Type}

/-- `P.held` verifies the two Keccak claims. `bind` pairs a particular
child's held proof with the transcript streams for its lookup.
`L` is the link shape and placement chosen by the registration. -/
def links (P : Pool A ι H O Pf) (L : Digest → Link) (bind : Digest → H → Streams → Prop)
    (check : Link → Streams → Prop) : Pool A ι H O Pf :=
  {P with held := fun d h priors => ∃ out inp S,
    P.held d h [out, inp] ∧ bind d h S ∧ check (L d) S ∧
    priors = out :: inp :: lookupClaims (L d) S}

theorem held_model (P : Pool A ι H O Pf) (L : Digest → Link) (bind : Digest → H → Streams → Prop)
    {d : Digest} {h : H} {priors : List (List E × E)}
    (shape : ∃ part host, OneShape (L d) part host)
    (proof : (links P L bind rows).held d h priors) :
    (links P L bind model).held d h priors ∧ priors.length = 5 := by
  obtain ⟨part, host, ok⟩ := shape
  obtain ⟨out, inp, S, kg, tape, hr, rfl⟩ := proof
  exact ⟨⟨out, inp, S, kg, tape, rows_model ok hr, rfl⟩, rfl⟩

/-- Only extraction for the *model* verifier is required to use the
compiled child. The accepted unified proof, its opening, the child tape
and the key digest do not change. -/
theorem extraction (P : Pool A ι H O Pf) (L : Digest → Link) (bind : Digest → H → Streams → Prop)
    (k : KeyList ι) (e : Experiment A ι)
    (shape : ∀ κ : CycleSound.Kind, k.Has κ → ∃ part host, OneShape (L (k.digest κ)) part host)
    (ext : CycleResolve.Extraction k (links P L bind model).parts.verifier e) :
    CycleResolve.Extraction k (links P L bind rows).parts.verifier e := by
  intro κ has tape a f n y π recorded accept
  obtain ⟨sh, key, o, hk, dyn, proof, opening⟩ := accept
  exact ext κ has tape a f n y π recorded
    ⟨sh, key, o, hk, dyn, (held_model P L bind (shape κ has) proof).1, opening⟩

#assert_std_axioms of_segment rows_model held_model extraction


open PanZk.Zkvm.CycleResidualSound PanZk.Zkvm.CycleSegment PanZk.Zkvm.CycleWork
open PanZk.Zkvm.CycleStep (StepKey)

/-- A four-lane endpoint with a template-backed pointer link in every
child. The decision and failure event use the emitted link rows.
Knowledge extraction is required only for the model verifier. The
Keccak argument, transcript binding, registration and table extraction
remain inputs to this reduction. -/
theorem endpoint {deg : Nat} (P : Pool A ι (ForestHeld ι) E ForestProof) (idx : List ι) (seen : OpeningLog)
    (L : Digest → Link) (bind : Digest → ForestHeld ι → Streams → Prop)
    (other : Prop) (ds : Nat → Digest) (play : Play ι deg) (b : CycleBase.BaseKey)
    (sk : StepKey) (t : CycleJoin.Tree) (ρ : Nat → Nat)
    (zero : (mapsAt P (ds 0)).weight (fun _ => 0) = 0)
    (lookup : ∀ κ : CycleSound.Kind, ∃ sh key, P.key (ds κ.index) = some (sh, key) ∧ key.taps = P.g.taps3)
    (hd : CycleJoin.Distinct (keys P ds t zero))
    (initial : b.start = empty) (state : b.p.stateOut.length = 9)
    (hwidth : 224 ≤ b.leaf.getD 4 0) (layout : CycleResidualSound.Layout sk ρ)
    (hmul : sk.c.mulRows = []) (four : sk.y.copies = 4)
    (hports : ∀ q ∈ sk.hs, q.output.length ≤ 17)
    (jc : t.j2.c = segJoin) (jp : t.j2.p = joinPorts) (jh : t.j2.hs = [])
    (copies : t.j2.y.copies = 1) (shared : t.j4.y.copies = 1)
    (hg : P.g.Fits) (hgs : sk.geo = P.g) (hgj : t.j2.geo = P.g)
    (shape : ∀ κ : CycleSound.Kind, (keys P ds t zero).Has κ →
      ∃ part host, OneShape (L ((keys P ds t zero).digest κ)) part host)
    (ext : CycleResolve.Extraction (keys P ds t zero) (links (forest P idx seen) L bind model).parts.verifier
      (experiment (links (forest P idx seen) L bind rows) (exceptional P idx seen other)
        (keys P ds t zero) play b sk t))
    {a : A} {f : Frame} {κ : CycleSound.Kind} {n : Counter} {coins : List E}
    (ok : Decision (keys P ds t zero)
      (experiment (links (forest P idx seen) L bind rows) (exceptional P idx seen other)
        (keys P ds t zero) play b sk t)
      a f κ n coins)
    (clean : ¬ Failure
      (experiment (links (forest P idx seen) L bind rows) (exceptional P idx seen other)
        (keys P ds t zero) play b sk t)
      (step sk) (merge t.j2) digest advance combine (keys P ds t zero) play κ n coins) :
    Segment (edge sk ρ) f.state ∧ ∃ log : Log, log.size = value n ∧
      Run (step sk) (merge t.j2)
        (fun s => b.Allows keccakP12 (s.drop 4) ∧ digest s = leafDigest keccakP12 (s.drop 4))
        log (stamp f.digest f.state) ∧ log.digest digest advance combine = f.digest := by
  exact CycleResidualSound.endpoint (links P L bind rows) idx seen other ds play b sk t ρ zero
    lookup hd initial state hwidth layout hmul four hports jc jp jh copies shared hg hgs hgj
    (extraction (forest P idx seen) L bind _ _ shape ext) ok clean

#assert_std_axioms endpoint

end PanZk.Zkvm.CycleLinkRows
