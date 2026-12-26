-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleResidualSound
import PanZk.Zkvm.TransparentLinksLowered
import Dsig.Tooth

/-! # The emitted pointer-link program in the recursive child verifier

`standard::verify_child` installs a `LinkReplay` after the two Keccak claims.
Its three exports precede the unification of the five claims. Here the
same program is used in the held verifier of an individual child and in
that of a pool member. The caller supplies the tape binding and Keccak
part. The reduction replaces the link *acceptance* check in child
extraction by satisfaction of the emitted template and input equations,
and the three claims read off the exports by the claims of the model's
verifier at the same prover words and draws (`lookupClaims_eq`).
-/
namespace PanZk.Zkvm.CycleLinkRows

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open PanZk.Zkvm.TransparentSheetpan PanZk.Zkvm.TransparentLinks
open PanZk.Zkvm.TransparentLinksSound PanZk.Zkvm.TransparentLinksSpec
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

/-- The claims of the model's verifier: the target, host and pointer
segment's lifted points with the values the prover sent for them. -/
def modelClaims (L : Link) (S : Streams) : List (List E × E) :=
  let Sh := shapeOf L
  let P := proverOf S L {}
  let u := chalOf S L {}
  let p := L.parts.headD default
  let h := L.hosts.headD default
  [(One.V.ptT Sh u ++ One.bitsPt p.seg.sel (L.bitVars - p.seg.vars), One.V.tbv Sh P u),
   (One.V.ptH Sh u ++ One.bitsPt h.seg.sel (L.bitVars - h.seg.vars), One.V.hbv Sh P u),
   (One.V.ptP Sh u ++ One.bitsPt h.ptrSeg.sel (L.bitVars - h.ptrSeg.vars), One.V.pbv Sh P u)]

/-- Each segment point has the segment's own number of coordinates, so the
exported point splits where `readClaim` splits it. -/
theorem point_lengths {L : Link} {p : Part} {h : Host} (H : OneShape L p h) {u : List BinExt320}
    (hu : u.length = (shapeOf L).N) :
    (One.V.ptT (shapeOf L) u).length = p.seg.vars ∧ (One.V.ptH (shapeOf L) u).length = h.seg.vars ∧
      (One.V.ptP (shapeOf L) u).length = h.ptrSeg.vars := by
  have F := H.facts
  have hc := c_eqs H
  have hev := H.entryVars
  have hseg : ∀ m k, m + k ≤ (shapeOf L).N → (Dsig.Piop.Twist.seg u m k).length = k := fun m k hmk => by
    unfold Dsig.Piop.Twist.seg; simp; omega
  have hcs : (shapeOf L).c1 = 7 + (shapeOf L).n + 1 + (shapeOf L).d ∧
      (shapeOf L).c2 = (shapeOf L).c1 + (shapeOf L).w ∧ (shapeOf L).c3 = (shapeOf L).c2 + 1 + (shapeOf L).ft ∧
      (shapeOf L).c4 = (shapeOf L).c3 + 2 + (shapeOf L).n ∧ (shapeOf L).c5 = (shapeOf L).c4 + 1 + (shapeOf L).st ∧
      (shapeOf L).N = (shapeOf L).c5 + 7 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have e1 := sh_w H
  have e2 := sh_ft H
  have e3 := sh_n H
  have e4 := sh_st H
  refine ⟨?_, ?_, ?_⟩
  · unfold One.V.ptT One.V.xt One.V.rI
    rw [List.length_append, List.length_append, List.length_take, List.length_take, List.length_drop,
      hseg _ _ (by omega), hseg _ _ (by omega), sh_sv H, sh_wk H, sh_ft H, sh_w H]
    have := F.sv6; have := F.fits; omega
  · unfold One.V.ptH One.V.xh One.V.rpt
    rw [List.length_append, List.length_drop, hseg _ _ (by omega), hseg _ _ (by omega), sh_st H, sh_n H, sh_pv H,
      F.hvars, Host.rowVars]
    omega
  · unfold One.V.ptP One.V.xp One.V.rpt
    rw [List.length_append, hseg _ _ (by omega), hseg _ _ (by omega), sh_n H, F.pvars, Host.rowVars]
    omega

/-- A claim exported at its slot is the claim read there. -/
theorem readClaim_eq {L : Link} {S : Streams} {slot e : Nat} {s : TransparentLinks.Seg} {pt : List BinExt320}
    {v : BinExt320} (hp : pt.length = s.vars) (hs : s.vars ≤ L.bitVars) (he : e = 6 * (slot * (L.bitVars + 1)))
    (h : ExportsAt S e (pt ++ One.bitsPt s.sel (L.bitVars - s.vars) ++ [v])) :
    readClaim L S slot s = (pt ++ One.bitsPt s.sel (L.bitVars - s.vars), v) := by
  have hb : (One.bitsPt (R := BinExt320) s.sel (L.bitVars - s.vars)).length = L.bitVars - s.vars := by
    simp [One.bitsPt]
  have cell : ∀ j, j < L.bitVars + 1 → extAt (F := bin320) S 2 (6 * (slot * (L.bitVars + 1) + j)) =
      (pt ++ One.bitsPt s.sel (L.bitVars - s.vars) ++ [v]).getD j 0 := fun j hj => by
    rw [Nat.mul_add, ← he]
    exact h j (by rw [List.length_append, List.length_append, hp, hb, List.length_singleton]; omega)
  unfold readClaim
  refine Prod.ext (congrArg (· ++ One.bitsPt s.sel (L.bitVars - s.vars)) ?_) ?_
  · refine List.ext_getElem (by simp [hp]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, cell i (by omega), List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_left h2, List.getElem?_eq_getElem h2, Option.getD_some]
  · show extAt (F := bin320) S 2 (6 * (slot * (L.bitVars + 1) + L.bitVars)) = v
    rw [cell _ (Nat.lt_succ_self _), List.getD_eq_getElem?_getD, List.getElem?_append_right
      (by rw [List.length_append, hp, hb]; omega), List.length_append, hp, hb,
      show L.bitVars - (s.vars + (L.bitVars - s.vars)) = 0 by omega]
    rfl

/-- **The claims handed to the unified argument are the model's.** The
exports of an accepted link hold, at the offsets `prepare_link` reads, the
points of the drawn challenges and the values of the accepted prover. -/
theorem lookupClaims_eq {L : Link} {S : Streams} {p : Part} {h : Host}
    (H : OneShape L p h) (m : model L S) : lookupClaims L S = modelClaims L S := by
  have F := H.facts
  have hpd : L.parts.headD default = p := by rw [H.parts]; rfl
  have hhd : L.hosts.headD default = h := by rw [H.hosts]; rfl
  obtain ⟨l1, l2, l3⟩ := point_lengths H (u := chalOf S L {}) (by simp [chalOf])
  have len : ∀ (s : TransparentLinks.Seg) (pt : List BinExt320) (v : BinExt320), pt.length = s.vars →
      s.vars ≤ L.bitVars → (pt ++ One.bitsPt s.sel (L.bitVars - s.vars) ++ [v]).length = L.bitVars + 1 := by
    intro s pt v hp hs
    simp [One.bitsPt, hp]; omega
  have ex := m.2
  unfold claimsOf ExportsClaims ExportsClaims ExportsClaims at ex
  simp only [hpd, hhd] at ex
  obtain ⟨x1, x2, x3, -⟩ := ex
  rw [len _ _ _ l1 F.tseg.1] at x2 x3
  rw [len _ _ _ l2 F.hseg.1] at x3
  unfold lookupClaims modelClaims
  simp only [hpd, hhd]
  rw [readClaim_eq l1 F.tseg.1 (by omega) x1, readClaim_eq l2 F.hseg.1 (by omega) x2,
    readClaim_eq l3 F.pseg.1 (by omega) x3]

variable {A H O Pf : Type}

/-- `P.held` verifies the two Keccak claims. `bind` pairs a particular
child's held proof with the transcript streams for its lookup.
`L` is the link shape and placement chosen by the registration. `claims` are
the three prior claims of the lookup, by default as `prepare_link` reads them. -/
def links (P : Pool A ι H O Pf) (L : Digest → Link) (bind : Digest → H → Streams → Prop)
    (check : Link → Streams → Prop) (claims : Link → Streams → List (List E × E) := lookupClaims) :
    Pool A ι H O Pf :=
  {P with held := fun d h priors => ∃ out inp S,
    P.held d h [out, inp] ∧ bind d h S ∧ check (L d) S ∧
    priors = out :: inp :: claims (L d) S}

theorem held_model (P : Pool A ι H O Pf) (L : Digest → Link) (bind : Digest → H → Streams → Prop)
    {d : Digest} {h : H} {priors : List (List E × E)}
    (shape : ∃ part host, OneShape (L d) part host)
    (proof : (links P L bind rows).held d h priors) :
    (links P L bind model modelClaims).held d h priors ∧ priors.length = 5 := by
  obtain ⟨part, host, ok⟩ := shape
  obtain ⟨out, inp, S, kg, tape, hr, rfl⟩ := proof
  have m := rows_model ok hr
  exact ⟨⟨out, inp, S, kg, tape, m, by rw [lookupClaims_eq ok m]⟩, rfl⟩

/-- Rows that hold do not let a child hand on other lookup claims than the
model's at the words and draws of its own tape. -/
#tooth other_lookup_claims_refused : ∀ {A H O Pf : Type} (P : Pool A ι H O Pf) (L : Digest → Link)
    (bind : Digest → H → Streams → Prop) (d : Digest) (h : H) (out inp : List E × E) (cs : List (List E × E)),
    (∃ part host, OneShape (L d) part host) → (∀ S, bind d h S → cs ≠ modelClaims (L d) S) →
    ¬ (links P L bind rows).held d h (out :: inp :: cs) := by
  intro A H O Pf P L bind d h out inp cs shape other held
  obtain ⟨⟨_, _, S, _, tape, _, eq⟩, _⟩ := held_model P L bind shape held
  exact other S tape (List.cons.inj (List.cons.inj eq).2).2

/-- Only extraction for the *model* verifier, on the model's own claims, is
required to use the compiled child. The accepted unified proof, its opening, the child tape
and the key digest do not change. -/
theorem extraction (P : Pool A ι H O Pf) (L : Digest → Link) (bind : Digest → H → Streams → Prop)
    (k : KeyList ι) (e : Experiment A ι)
    (shape : ∀ κ : CycleSound.Kind, k.Has κ → ∃ part host, OneShape (L (k.digest κ)) part host)
    (ext : CycleResolve.Extraction k (links P L bind model modelClaims).parts.verifier e) :
    CycleResolve.Extraction k (links P L bind rows).parts.verifier e := by
  intro κ has tape a f n y π recorded accept
  obtain ⟨sh, key, o, hk, dyn, proof, opening⟩ := accept
  exact ext κ has tape a f n y π recorded
    ⟨sh, key, o, hk, dyn, (held_model P L bind (shape κ has) proof).1, opening⟩

/-- The emitted piece's rows are the lowered rows of `lowered_count`. -/
theorem rows_good {L : Link} {S : Streams} (r : rows L S) :
    ∃ w, TransparentSheetpan.Good (lower (progOf L)) w S := by
  obtain ⟨seg, piece, inputs, words⟩ := r
  rw [tmpl_piece] at piece
  exact ⟨seg 0, (piece.1 (region (progOf L)) (by simp [Dsig.Sheetpan.Piece.regions])).1, inputs, words⟩

open Classical in
/-- **A child whose table breaks the pointer relation is held on few draws.**
`h u` is the held proof a child gives when the draws of its lookup are `u`,
`Q` its lookup prover and `W` its table, fixed before them. Where the tape
bound to `h u` carries `Q`'s messages, `u` and the claims true of `W`, and
`W` has a pointer that is not one-hot or an enabled read that is not the
entry its pointer selects (`One.Good` fails), at most
`errorNumerator / 2^320` of the draws have any priors under which the held
verifier, with the emitted rows, accepts. -/
theorem held_count (P : Pool A ι H O Pf) (L : Digest → Link) (bind : Digest → H → Streams → Prop)
    {d : Digest} {p : Part} {ho : Host} (shape : OneShape (L d) p ho) (h : List BinExt320 → H)
    (Q : One.Prover BinExt320) (W : Nat → Nat) (hW : ∀ q, W q < 2 ^ 64)
    (tape : ∀ u S, bind d (h u) S → S = TransparentLinksLowered.streamsOf (L d) Q u W)
    (bad : ¬ One.Good (shapeOf (L d)) (TransparentLinksLowered.tablesOf (L d) W)) :
    ((Dsig.Piop.Twist.tuples BinExt320.elems (shapeOf (L d)).N).filter fun u =>
        decide (∃ priors, (links P L bind rows).held d (h u) priors)).length * 2 ^ 320 ≤
      One.errorNumerator (shapeOf (L d)) * (2 ^ 320) ^ (shapeOf (L d)).N := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (TransparentLinksLowered.length_filter_mono _ _ _ fun u _ hu => ?_))
    (TransparentLinksLowered.lowered_count shape Q W hW bad)
  obtain ⟨_, _, _, S, _, bound, good, _⟩ := of_decide_eq_true hu
  rw [tape u S bound] at good
  exact decide_eq_true (rows_good good)

#assert_std_axioms of_segment rows_model point_lengths readClaim_eq lookupClaims_eq held_model
  other_lookup_claims_refused extraction rows_good held_count


open PanZk.Zkvm.CycleResidualSound PanZk.Zkvm.CycleSegment PanZk.Zkvm.CycleWork
open PanZk.Zkvm.CycleStep (StepKey)

/-- A four-lane endpoint with a template-backed pointer link in every
child. The decision and failure event use the emitted link rows.
Knowledge extraction is required only for the model verifier on its own
lookup claims. The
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
    (ext : CycleResolve.Extraction (keys P ds t zero) (links (forest P idx seen) L bind model modelClaims).parts.verifier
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
