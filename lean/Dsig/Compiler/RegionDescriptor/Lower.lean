import Dsig.Compiler.RegionDescriptor.WordOps

/-! # `Dsig.Compiler.RegionDescriptor.Lower` — word regions to gates

`Region.IsWord` is the fragment of the open region hypergraph IR whose ports carry 64-bit words:
`prim`, `const` below `W64`, wiring, `seq`, `par`, `gamma` and `theta`. `lowerPanToRegion_isWord`
puts every pure Pancake statement with word constants in it.

`lowerRegion` builds the gates of a region from the wires of its input words (64 wires each,
least significant first). `gamma` builds both arms and multiplexes every output word on "last
port ≠ 0"; `theta n` builds its body `n` times. `lowerRegion_spec`: when the input wires carry
the words of `v`, each below `W64`, the output wires carry the words of `r.eval v`, which stay
below `W64`, and at most `gateCost r` gates were appended. Outside `IsWord` (the field tensor
boxes, table reads and optics) `lowerRegion` returns no wires and nothing is claimed. -/

namespace Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-- Regions over 64-bit words lowered by `RegionDescriptor`: `BOp.IsWord` ops (no `div`/`rem`),
no field tensor box, table read or optic, and constants below `W64`. -/
def Region.IsWord : {a b : Nat} → Region a b → Prop
  | _, _, .prim op => op.IsWord
  | _, _, .const c => c < W64
  | _, _, .wire _ => True
  | _, _, .seq f g => f.IsWord ∧ g.IsWord
  | _, _, .par f g => f.IsWord ∧ g.IsWord
  | _, _, .gamma t e => t.IsWord ∧ e.IsWord
  | _, _, .theta _ body => body.IsWord
  | _, _, .matVec _ _ _ => False
  | _, _, .hadamard _ => False
  | _, _, .lut _ => False
  | _, _, .optic _ _ => False

/-- Every constant of the expression is a word and every primitive op is in `BOp.IsWord`. -/
def PureExp.constsOk {k : Nat} : PureExp k → Prop
  | .const c => c < W64
  | .var _ => True
  | .bin op a b => op.IsWord ∧ a.constsOk ∧ b.constsOk

/-- Every constant of the statement is a word. -/
def PureStmt.constsOk {k : Nat} : PureStmt k → Prop
  | .assign _ e => e.constsOk
  | .seq a b => a.constsOk ∧ b.constsOk
  | .ite c t e => c.constsOk ∧ t.constsOk ∧ e.constsOk
  | .rep _ body => body.constsOk

theorem lowerExp_isWord {k : Nat} : ∀ e : PureExp k, e.constsOk → (lowerExp e).IsWord
  | .const _, h => ⟨trivial, h⟩
  | .var _, _ => trivial
  | .bin _ a b, h => ⟨trivial, ⟨lowerExp_isWord a h.2.1, lowerExp_isWord b h.2.2⟩, h.1⟩

/-- A pure statement whose constants are words lowers to a word region. -/
theorem lowerPanToRegion_isWord {k : Nat} : ∀ s : PureStmt k, s.constsOk → (lowerPanToRegion s).IsWord
  | .assign _ e, h => ⟨trivial, ⟨trivial, lowerExp_isWord e h⟩, trivial⟩
  | .seq a b, h => ⟨lowerPanToRegion_isWord a h.1, lowerPanToRegion_isWord b h.2⟩
  | .ite c t e, h => ⟨trivial, ⟨trivial, lowerExp_isWord c h.1⟩,
      lowerPanToRegion_isWord t h.2.1, lowerPanToRegion_isWord e h.2.2⟩
  | .rep _ body, h => lowerPanToRegion_isWord body h

end Dsig.Compiler.PanCatenaWeld

namespace Dsig.Compiler.RegionDescriptor

open Dsig.Compiler.PanCatenaWeld
open Dsig.Category

set_option autoImplicit false

/-- A vector of words: the wires of each port. -/
abbrev Words (n : Nat) : Type := Fin n → List Nat

/-- `if c then t else e` on each of `m` words. -/
def muxWords (c : Nat) : (m : Nat) → Words m → Words m → Gs → Words m × Gs
  | 0, _, _, gs => (fun i => i.elim0, gs)
  | m + 1, t, e, gs =>
    let r := wMux c (t 0) (e 0) gs
    let rs := muxWords c m (fun i => t i.succ) (fun i => e i.succ) r.2
    (Fin.cases r.1 rs.1, rs.2)

/-- `n` copies of a builder in sequence, each fed the words of the one before. -/
def iterG {k : Nat} (body : Words k → Gs → Words k × Gs) : Nat → Words k → Gs → Words k × Gs
  | 0, ws, gs => (ws, gs)
  | n + 1, ws, gs =>
    let r := body ws gs
    iterG body n r.1 r.2

/-- The gates of a region, given the wires of its input words. -/
def lowerRegion (k : Consts) : {a b : Nat} → Region a b → Words a → Gs → Words b × Gs
  | _, _, .prim op => fun ws gs =>
    let r := primG k op (ws ⟨0, by decide⟩) (ws ⟨1, by decide⟩) gs
    (fun _ => r.1, r.2)
  | _, _, .const c => fun _ gs =>
    let w := wConst k (BitVec.ofNat 64 c)
    (fun _ => w, gs)
  | _, _, .wire f => fun ws gs => (fun j => ws (f j), gs)
  | _, _, .seq f g => fun ws gs =>
    let r := lowerRegion k f ws gs
    lowerRegion k g r.1 r.2
  | _, _, .par f g => fun ws gs =>
    let r1 := lowerRegion k f (fstVec ws) gs
    let r2 := lowerRegion k g (sndVec ws) r1.2
    (appendVec r1.1 r2.1, r2.2)
  | _, _, .gamma (n := n) (m := m) t e => fun ws gs =>
    let c := wNonzero k.ff (ws (Fin.last n)) gs
    let rt := lowerRegion k t (fun i => ws i.castSucc) c.2
    let re := lowerRegion k e (fun i => ws i.castSucc) rt.2
    muxWords c.1 m rt.1 re.1 re.2
  | _, _, .theta n body => fun ws gs => iterG (lowerRegion k body) n ws gs
  | _, _, .matVec _ _ _ => fun _ gs => (fun _ => [], gs)
  | _, _, .hadamard _ => fun _ gs => (fun _ => [], gs)
  | _, _, .lut _ => fun _ gs => (fun _ => [], gs)
  | _, _, .optic _ _ => fun _ gs => (fun _ => [], gs)

/-- A bound on the gates `lowerRegion` appends. -/
def gateCost : {a b : Nat} → Region a b → Nat
  | _, _, .prim op => primCost op
  | _, _, .const _ => 0
  | _, _, .wire _ => 0
  | _, _, .seq f g => gateCost f + gateCost g
  | _, _, .par f g => gateCost f + gateCost g
  | _, _, .gamma (m := m) t e => 64 + gateCost t + gateCost e + 192 * m
  | _, _, .theta n body => n * gateCost body
  | _, _, .matVec _ _ _ => 0
  | _, _, .hadamard _ => 0
  | _, _, .lut _ => 0
  | _, _, .optic _ _ => 0

section
variable {pin : Nat → Bool}

theorem muxWords_spec {c : Nat} {cb : Bool} : ∀ (m : Nat) (t e : Words m) (T E : Fin m → BitVec 64)
    (gs : Gs), BitR pin gs c cb → (∀ i, WordR pin gs (t i) (T i)) → (∀ i, WordR pin gs (e i) (E i)) →
    Step gs (muxWords c m t e gs).2 ∧
      (∀ j, WordR pin (muxWords c m t e gs).2 ((muxWords c m t e gs).1 j) (if cb then T j else E j)) ∧
      (muxWords c m t e gs).2.length ≤ gs.length + 192 * m
  | 0, _, _, _, _, gs, _, _, _ => ⟨Step.refl gs, fun j => j.elim0, Nat.le_refl _⟩
  | m + 1, t, e, T, E, gs, hc, ht, he => by
    obtain ⟨s1, w1⟩ := wMux_spec hc (ht 0) (he 0)
    have l1 := wMux_length c (t 0) (e 0) gs
    rw [(ht 0).length] at l1
    obtain ⟨s2, w2, l2⟩ := muxWords_spec m (fun i => t i.succ) (fun i => e i.succ)
      (fun i => T i.succ) (fun i => E i.succ) _ (hc.mono s1) (fun i => (ht i.succ).mono s1)
      (fun i => (he i.succ).mono s1)
    refine ⟨s1.trans s2, fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) j
      · exact w1.mono s2
      · exact w2 i
    · simp only [muxWords]; omega

theorem iterG_spec {k : Consts} {n : Nat} {body : Words n → Gs → Words n × Gs}
    {F : (Fin n → Nat) → (Fin n → Nat)} {C : Nat}
    (hbody : ∀ (ws : Words n) (v : Fin n → Nat) (gs : Gs), ConstsR pin gs k → (∀ i, v i < W64) →
      (∀ i, WordR pin gs (ws i) (BitVec.ofNat 64 (v i))) →
      Step gs (body ws gs).2 ∧
        (∀ j, WordR pin (body ws gs).2 ((body ws gs).1 j) (BitVec.ofNat 64 (F v j))) ∧
        (∀ j, F v j < W64) ∧ (body ws gs).2.length ≤ gs.length + C) :
    ∀ (t : Nat) (ws : Words n) (v : Fin n → Nat) (gs : Gs), ConstsR pin gs k → (∀ i, v i < W64) →
      (∀ i, WordR pin gs (ws i) (BitVec.ofNat 64 (v i))) →
      Step gs (iterG body t ws gs).2 ∧
        (∀ j, WordR pin (iterG body t ws gs).2 ((iterG body t ws gs).1 j)
          (BitVec.ofNat 64 (iterate F t v j))) ∧
        (∀ j, iterate F t v j < W64) ∧ (iterG body t ws gs).2.length ≤ gs.length + t * C
  | 0, _, _, gs, _, hv, hw => ⟨Step.refl gs, hw, hv, by simp [iterG]⟩
  | t + 1, ws, v, gs, hk, hv, hw => by
    obtain ⟨s1, w1, v1, l1⟩ := hbody ws v gs hk hv hw
    obtain ⟨s2, w2, v2, l2⟩ := iterG_spec hbody t _ _ _ (hk.mono s1) v1 w1
    refine ⟨s1.trans s2, w2, v2, ?_⟩
    simp only [iterG, Nat.succ_mul]; omega

/-- **The lowering computes `Region.eval`.** On a word region whose input wires carry the words
of `v`, the output wires carry the words of `r.eval v`. -/
theorem lowerRegion_spec {k : Consts} : ∀ {a b : Nat} (r : Region a b), r.IsWord →
    ∀ (ws : Words a) (v : Fin a → Nat) (gs : Gs), ConstsR pin gs k → (∀ i, v i < W64) →
      (∀ i, WordR pin gs (ws i) (BitVec.ofNat 64 (v i))) →
      Step gs (lowerRegion k r ws gs).2 ∧
        (∀ j, WordR pin (lowerRegion k r ws gs).2 ((lowerRegion k r ws gs).1 j)
          (BitVec.ofNat 64 (r.eval v j))) ∧
        (∀ j, r.eval v j < W64) ∧ (lowerRegion k r ws gs).2.length ≤ gs.length + gateCost r
  | _, _, .prim op, hop, ws, v, gs, hk, hv, hw => by
    obtain ⟨s, w⟩ := primG_spec hk op hop (hw ⟨0, by decide⟩) (hw ⟨1, by decide⟩)
    refine ⟨s, fun _ => w.cast (evalBOp_word op _ _ (hv _) (hv _)).symm, fun _ => evalBOp_lt _ _ _, ?_⟩
    exact primG_length k op _ _ gs (hw _).length (hw _).length
  | _, _, .const c, hc, _, _, gs, hk, _, _ =>
    ⟨Step.refl gs, fun _ => wConst_spec hk _, fun _ => hc, Nat.le_refl _⟩
  | _, _, .wire f, _, _, _, gs, _, hv, hw =>
    ⟨Step.refl gs, fun j => hw (f j), fun j => hv (f j), Nat.le_refl _⟩
  | _, _, .seq f g, hr, ws, v, gs, hk, hv, hw => by
    obtain ⟨s1, w1, v1, l1⟩ := lowerRegion_spec f hr.1 ws v gs hk hv hw
    obtain ⟨s2, w2, v2, l2⟩ := lowerRegion_spec g hr.2 _ _ _ (hk.mono s1) v1 w1
    refine ⟨s1.trans s2, w2, v2, ?_⟩
    simp only [lowerRegion, gateCost]; omega
  | _, _, .par (a := a) (b := b) f g, hr, ws, v, gs, hk, hv, hw => by
    obtain ⟨s1, w1, v1, l1⟩ := lowerRegion_spec f hr.1 (fstVec ws) (fstVec v) gs hk
      (fun i => hv _) (fun i => hw _)
    obtain ⟨s2, w2, v2, l2⟩ := lowerRegion_spec g hr.2 (sndVec ws) (sndVec v) _ (hk.mono s1)
      (fun i => hv _) (fun i => (hw _).mono s1)
    refine ⟨s1.trans s2, fun j => ?_, fun j => ?_, ?_⟩
    · simp only [lowerRegion, Region.eval, appendVec]
      split
      · exact (w1 _).mono s2
      · exact w2 _
    · simp only [Region.eval, appendVec]
      split
      · exact v1 _
      · exact v2 _
    · simp only [lowerRegion, gateCost]; omega
  | _, _, .gamma (n := n) (m := m) t e, hr, ws, v, gs, hk, hv, hw => by
    obtain ⟨s0, c0⟩ := wNonzero_spec hk.2 (hw (Fin.last n))
    have l0 := wNonzero_length k.ff (ws (Fin.last n)) gs
    rw [(hw (Fin.last n)).length] at l0
    obtain ⟨s1, w1, v1, l1⟩ := lowerRegion_spec t hr.1 (fun i => ws i.castSucc)
      (fun i => v i.castSucc) _ (hk.mono s0) (fun i => hv _) (fun i => (hw _).mono s0)
    obtain ⟨s2, w2, v2, l2⟩ := lowerRegion_spec e hr.2 (fun i => ws i.castSucc)
      (fun i => v i.castSucc) _ (hk.mono (s0.trans s1)) (fun i => hv _)
      (fun i => (hw _).mono (s0.trans s1))
    obtain ⟨s3, w3, l3⟩ := muxWords_spec m _ _ _ _ _ ((c0.mono s1).mono s2)
      (fun i => (w1 i).mono s2) w2
    have hcond : (BitVec.ofNat 64 (v (Fin.last n)) != 0#64) = decide (v (Fin.last n) ≠ 0) := by
      rw [Bool.eq_iff_iff]
      simp [ofNat_eq_zero_iff (hv (Fin.last n))]
    refine ⟨s0.trans (s1.trans (s2.trans s3)), fun j => ?_, fun j => ?_, ?_⟩
    · refine (w3 j).cast ?_
      simp only [Region.eval, hcond]
      by_cases h : v (Fin.last n) = 0 <;> simp [h]
    · simp only [Region.eval]
      split
      · exact v1 j
      · exact v2 j
    · simp only [lowerRegion, gateCost]; omega
  | _, _, .theta n body, hr, ws, v, gs, hk, hv, hw =>
    iterG_spec (fun ws v gs hk hv hw => lowerRegion_spec body hr ws v gs hk hv hw) n ws v gs hk hv hw

end

end Dsig.Compiler.RegionDescriptor
