-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsTreeSound
import PanZk.Zkvm.DirectoryWebAttestedChild.Readers

/-! # The response tree contract at the two public HTTPS entries -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.MlDsaBook (IsPerm)
open PanZk.Zkvm.SolanaSquared.Book (w64)
open PanZk.WitnessedCall (Bytes realPrimitives appStream)
open PanZk.WitnessedCall.RecordBook (RecordsAt)

set_option autoImplicit false

/-- At the entry, the authenticated opener supplies the last advice
index and the five bytes of each TLS header. The sentinel checked by
the caller then lets us conclude the original top-level contract. -/
theorem treeTop_of_opened {big : SemBook} {cell : Nat} (hb : HasPublicHttps big cell)
    {sp : SpongeRel} (hp : IsPerm sp) {m : Heap} {r : SRec} (hd : BookSem big m sp r)
    (hr : r.region = 24#64) (ok : r.status = 0#64)
    {opened : List Bytes} {s plain : Bytes}
    (sentinel : (m (m (m r.ret).2).1).1 = 0#64)
    (layout : RecordsAt m r.arg0 opened)
    (openedOk : appStream realPrimitives true s 0 opened = some plain)
    (closed : ∃ i, opened.length = i + 1 ∧ (m (r.carry.getD 2 0#64 + w64 (6*i))).2 = 21#64)
    (headers : ∀ t ∈ opened, t.take 5 = [23,3,3,(t.length-5)/256,(t.length-5)%256]) :
    DirectoryWebChild.treeTopC m r.arg0 r.arg1 r.carry r.ret := by
  intro hl hi hbnd hn hlt
  obtain ⟨signed, len, laid, endp, early, hash⟩ :=
    treeLayout_sound hb hp hd hr ok hl hi hbnd hn hlt
  rw [endp] at sentinel
  have eq := same_records (advice := r.carry.getD 2 0#64) layout laid
    (appStream_headers layout openedOk) sentinel closed (fun i hi => early i (by rwa [len] at hi))
  subst signed
  obtain ⟨roots, hs, hm⟩ := hash headers
  exact ⟨opened, roots, len, layout, hs, hm, endp, early⟩

#assert_std_axioms treeTop_of_opened
#print axioms treeTop_of_opened
end PanZk.Zkvm.SolanaSquared.PublicHttps
