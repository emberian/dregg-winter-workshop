import Dsig.Verifier.WiringCRecvRecord
import Dsig.Verifier.WordRowsCRecvRecord
import Dsig.Verifier.ClaimBatchCRecv
import Dsig.Verifier.LeafLay
import Dsig.Verifier.IntMulCRecord

/-! # The recorded receivers draw their challenges in order

For the wiring's, the word rows', the claim batch's and the multiplier's recorded receivers, the draw events of
`recordedEvents` are `draw 0, draw 1, …, draw (D - 1)` in order, `D` the final token's count
(`*_draws`): the transcript's `drawn` words are then the challenge slots' limbs challenge by
challenge (`LeafLay.drawn_range`).

Each is a token invariant (`LeafLay.Inv`) carried through the receiver by a map of instances,
not by an induction over the receiver: `ITree w` with tokens `{t // Inv t}` is an instance of the
receiver's class whose operations are the recording instance's with the invariant's proof beside
the token, and the projection to the recording instance commutes with every operation (`valHom`,
by `rfl`), so the receiver's `receive_hom` gives that the recorded run's token is the projection
of one that carries the invariant. -/

namespace Dsig.Verifier.LeafInv

open Dsig.Compiler.Trace
open Dsig.Verifier.LeafLay
open Dsig.Verifier.WiringCRecord (TreeOf)

set_option autoImplicit false

/-- Recording handles beside tokens that carry the invariant. -/
def ITree (_ : UInt64 → UInt64) : Type := Tree

/-- A recording token with its invariant. -/
abbrev ITok : Type := {t : RTok // Inv t}

/-- The recording `recv` on a token with the invariant. -/
def irecv (t : ITok) (tag k : UInt64) : ITok :=
  ⟨{ t.1 with
    s := t.1.s ++ ((List.range k.toNat).map fun i => Tree.leaf (.recv tag.toNat t.1.d i)).toArray
    ev := t.1.ev ++ ((List.range k.toNat).map fun i => TEv.recv tag.toNat t.1.d i).toArray },
    inv_recv t.1 t.2 tag.toNat t.1.d k.toNat _⟩

/-- The recording `draw` on a token with the invariant. -/
def idraw (t : ITok) : ITok :=
  ⟨{ t.1 with s := t.1.s.push (.leaf (.draw t.1.d)), d := t.1.d + 1, ev := t.1.ev.push (.draw t.1.d) },
    inv_draw t.1 t.2 _⟩

/-! ## The wiring -/

section wiring

open Dsig.Verifier.WiringC hiding zero one bit eqBit

instance instWiring (w : UInt64 → UInt64) : WiringC.RecvOps (ITree w) ITok where
  mul := mkMul
  add := mkAdd
  zero := zeroT
  one := oneT
  coord i := .leaf (.coord i)
  eq b n i := eqTree b n.toNat i.toNat
  word := w
  push t h := ⟨{ t.1 with s := t.1.s.push h }, t.2⟩
  get t i := t.1.s.getD i.toNat zeroT
  len t := UInt64.ofNat t.1.s.size
  isZero _ := false
  addEqMul a h b n i := mkAdd a (mkMul h (eqTree b n.toNat i.toNat))
  recv := irecv
  draw := idraw
  assertZero t h := ⟨{ t.1 with asserts := t.1.asserts.push h }, t.2⟩

theorem wiringHom (w : UInt64 → UInt64) :
    WiringCRecv.RHom (H₁ := ITree w) (T₁ := ITok) (H₂ := TreeOf w) (T₂ := RTok) (fun x => x) Subtype.val where
  mul _ _ := rfl
  add _ _ := rfl
  zero := rfl
  one := rfl
  coord _ := rfl
  eq _ _ _ := rfl
  word _ := rfl
  push _ _ := rfl
  get _ _ := rfl
  len _ := rfl
  isZero _ := rfl
  addEqMul _ _ _ _ _ := rfl
  recv _ _ _ := rfl
  draw _ := rfl
  assertZero _ _ := rfl

/-- **The wiring's recorded receiver draws its challenges in order.** -/
theorem wiring_draws (w : UInt64 → UInt64) (bw nB : UInt64) :
    drawIdx (WiringCRecvRecord.recordedEvents w bw nB) =
      List.range (draws (WiringCRecvRecord.recordedEvents w bw nB)) := by
  have e := WiringCRecv.receive_hom (wiringHom w) (⟨RTok.start #[], inv_start _⟩ : ITok) bw nB
  have h : Inv (WiringCRecvRecord.recordedTok w bw nB) := by
    rw [WiringCRecvRecord.recordedTok, ← e]
    exact (receive (H := ITree w) (⟨RTok.start #[], inv_start _⟩ : ITok) bw nB).2
  unfold draws WiringCRecvRecord.recordedEvents
  rw [h, List.length_range]

end wiring

/-! ## The word rows -/

section wordRows

open Dsig.Verifier.WordRowsC hiding zero one bit eqBit

instance instWordRows (w : UInt64 → UInt64) : WordRowsC.RecvOps (ITree w) ITok where
  mul := mkMul
  add := mkAdd
  zero := zeroT
  one := oneT
  coord i := .leaf (.coord i)
  eq b n i := eqTree b n.toNat i.toNat
  word := w
  push t h := ⟨{ t.1 with s := t.1.s.push h }, t.2⟩
  get t i := t.1.s.getD i.toNat zeroT
  len t := UInt64.ofNat t.1.s.size
  isZero _ := false
  addEqMul a h b n i := mkAdd a (mkMul h (eqTree b n.toNat i.toNat))
  strideSum t zb K wb n base stride count :=
    ⟨{ t.1 with s := WiringC.strideSum (H := TreeOf w) t.1.s zb K wb n base stride count }, t.2⟩
  recv := irecv
  draw := idraw
  assertZero t h := ⟨{ t.1 with asserts := t.1.asserts.push h }, t.2⟩
  node i := .leaf (.cst 3 i 0)
  inv _ := .leaf (.cst 4 0 0)

theorem wordRowsHom (w : UInt64 → UInt64) :
    WordRowsCRecv.RHom (H₁ := ITree w) (T₁ := ITok) (H₂ := TreeOf w) (T₂ := RTok) (fun x => x) Subtype.val where
  mul _ _ := rfl
  add _ _ := rfl
  zero := rfl
  one := rfl
  coord _ := rfl
  eq _ _ _ := rfl
  word _ := rfl
  push _ _ := rfl
  get _ _ := rfl
  len _ := rfl
  isZero _ := rfl
  addEqMul _ _ _ _ _ := rfl
  strideSum _ _ _ _ _ _ _ _ := rfl
  recv _ _ _ := rfl
  draw _ := rfl
  assertZero _ _ := rfl
  node _ := rfl
  inv := rfl

/-- **The word rows' recorded receiver draws its challenges in order.** -/
theorem wordRows_draws (w : UInt64 → UInt64) :
    drawIdx (WordRowsCRecvRecord.recordedEvents w) = List.range (draws (WordRowsCRecvRecord.recordedEvents w)) := by
  have e := WordRowsCRecv.receive_hom (wordRowsHom w)
    (@WordRowsCRun.recvOk_words (ITree w) ITok (TreeOf w) RTok (instWordRows w).toOps
      (WordRowsCRecvRecord.instRecvTree w).toOps fun _ => rfl)
    (⟨RTok.start #[], inv_start _⟩ : ITok)
  have h : Inv (WordRowsCRecvRecord.recordedTok w) := by
    rw [WordRowsCRecvRecord.recordedTok, ← e]
    exact (receive (H := ITree w) (⟨RTok.start #[], inv_start _⟩ : ITok)).2
  unfold draws WordRowsCRecvRecord.recordedEvents
  rw [h, List.length_range]

end wordRows

/-! ## The claim batch -/

section claimBatch

open Dsig.Verifier.ClaimBatchC hiding zero one bit eqBit top

instance instClaimBatch (w : UInt64 → UInt64) : ClaimBatchC.RecvOps (ITree w) ITok where
  mul := mkMul
  add := mkAdd
  zero := zeroT
  one := oneT
  coord i := .leaf (.coord i)
  eq b n i := eqTree b n.toNat i.toNat
  word := w
  push t h := ⟨{ t.1 with s := t.1.s.push h }, t.2⟩
  get t i := t.1.s.getD i.toNat zeroT
  len t := UInt64.ofNat t.1.s.size
  isZero _ := false
  recv := irecv
  draw := idraw
  assertZero t h := ⟨{ t.1 with asserts := t.1.asserts.push h }, t.2⟩
  absorb t tag h := ⟨{ t.1 with ev := t.1.ev.push (.absorb tag.toNat h) }, inv_absorb t.1 t.2 _ _⟩
  absorbWord t tag x := ⟨{ t.1 with ev := t.1.ev.push (.absorbWord tag.toNat x) }, inv_absorbWord t.1 t.2 _ _⟩

theorem claimBatchHom (w : UInt64 → UInt64) :
    ClaimBatchCRecv.RHom (H₁ := ITree w) (T₁ := ITok) (H₂ := TreeOf w) (T₂ := RTok) (fun x => x) Subtype.val where
  mul _ _ := rfl
  add _ _ := rfl
  zero := rfl
  one := rfl
  coord _ := rfl
  eq _ _ _ := rfl
  word _ := rfl
  push _ _ := rfl
  get _ _ := rfl
  len _ := rfl
  isZero _ := rfl
  recv _ _ _ := rfl
  draw _ := rfl
  assertZero _ _ := rfl
  absorb _ _ _ := rfl
  absorbWord _ _ _ := rfl

/-- **The claim batch's recorded receiver draws its challenges in order.** -/
theorem claimBatch_draws (w : UInt64 → UInt64) (K : UInt64) (defer : Bool) (init : Array Tree) :
    drawIdx (ClaimBatchCRecv.recordedEvents w K defer init) =
      List.range (draws (ClaimBatchCRecv.recordedEvents w K defer init)) := by
  have e := ClaimBatchCRecv.receive_hom (claimBatchHom w) (⟨RTok.start init, inv_start _⟩ : ITok) K defer
  have h : Inv (receive (H := TreeOf w) (RTok.start init) K defer) := by
    rw [← e]
    exact (receive (H := ITree w) (⟨RTok.start init, inv_start _⟩ : ITok) K defer).2
  unfold draws ClaimBatchCRecv.recordedEvents
  rw [h, List.length_range]

end claimBatch

/-! ## The multiplier -/

section intMul

open Dsig.Verifier.IntMulC

instance instIntMul (w : UInt64 → UInt64) : IntMulC.Ops (ITree w) ITok where
  mul := mkMul
  add := mkAdd
  sub := mkSub
  zero := zeroT
  one := oneT
  isZero _ := false
  frob h j := mkFrob h j.toNat
  gpow o := .leaf (.cst 0 o 0)
  basis t j := .leaf (.cst 1 t j)
  eqIdx t b n i := IntMulCRecord.eqTabT ((List.range n.toNat).map fun k => t.1.s.getD (b.toNat + k) zeroT) i.toNat
  word := w
  push t h := ⟨{ t.1 with s := t.1.s.push h }, t.2⟩
  get t i := t.1.s.getD i.toNat zeroT
  len t := UInt64.ofNat t.1.s.size
  recv := irecv
  draw := idraw
  assertZero t h := ⟨{ t.1 with asserts := t.1.asserts.push h }, t.2⟩

theorem intMulHom (w : UInt64 → UInt64) :
    IntMulCRecord.Hom (H₁ := ITree w) (T₁ := ITok) (H₂ := TreeOf w) (T₂ := RTok) (fun x => x) Subtype.val where
  mul _ _ := rfl
  add _ _ := rfl
  sub _ _ := rfl
  zero := rfl
  one := rfl
  frob _ _ := rfl
  gpow _ := rfl
  basis _ _ := rfl
  eqIdx _ _ _ _ := rfl
  word _ := rfl
  push _ _ := rfl
  get _ _ := rfl
  len _ := rfl
  recv _ _ _ := rfl
  draw _ := rfl
  assertZero _ _ := rfl

/-- **The multiplier's recorded receiver draws its challenges in order.** -/
theorem intMul_draws (w : UInt64 → UInt64) :
    drawIdx (IntMulCRecord.recordedEvents w) = List.range (draws (IntMulCRecord.recordedEvents w)) := by
  have e := IntMulCRecord.receive_hom (intMulHom w) (⟨RTok.start #[], inv_start _⟩ : ITok)
  have h : Inv (receive (H := TreeOf w) (RTok.start #[])) := by
    rw [← e]
    exact (receive (H := ITree w) (⟨RTok.start #[], inv_start _⟩ : ITok)).2
  unfold draws IntMulCRecord.recordedEvents
  rw [h, List.length_range]

end intMul

#assert_std_axioms wiring_draws wordRows_draws claimBatch_draws intMul_draws

end Dsig.Verifier.LeafInv
