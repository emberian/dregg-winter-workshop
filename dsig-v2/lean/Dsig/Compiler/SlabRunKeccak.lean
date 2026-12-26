import Dsig.Compiler.SlabRun
import Dsig.Compiler.SlabCallKeccak

/-!
# `Dsig.Compiler.SlabRunKeccak` — running a circuit's `Keccak-f[1600]` call blocks

The relation of `keccakFCo` fixes all 25 output words: they are `keccakF` of the 25 input words.
`keccakFRun` is that function, and `keccakFns_ok` says it is what every block of a circuit whose
call blocks are all `keccakFCo` enforces (`FnOk`), so `Circuit.run_eq` runs such a circuit's
definitions to its witness. `PanZk.Keccak.KeccakCall` lifts row circuits to circuits of this kind.
-/

namespace Dsig.Compiler.SlabCall

open Dsig.Compiler.SlabKeccak

set_option autoImplicit false

/-- `Keccak-f[1600]` as the function the coprocessor computes. -/
def keccakFRun (i : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 25).map (keccakF fun j => i.getD j 0)

/-- The coprocessor's relation fixes its outputs. -/
theorem keccakFRun_det (i o : List (BitVec 64)) (h : keccakFCo.Rel i o) : o = keccakFRun i := by
  obtain ⟨_, ho, hk⟩ := h
  apply List.ext_getElem (by simp [keccakFRun, ho])
  intro n h1 _
  have hn : n < 25 := by rw [ho] at h1; exact h1
  have := hk n hn
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
  simp [keccakFRun, this]

/-- Every call block runs `keccakFRun`. -/
def keccakFns : Fns := fun _ => some keccakFRun

/-- **A circuit whose call blocks are all `Keccak-f[1600]` runs them by `keccakFRun`.** -/
theorem keccakFns_ok (c : Circuit) (h : ∀ b ∈ c.calls, b.co = keccakFCo) : FnOk c keccakFns := by
  intro k b run hb hrun i o hrel
  rw [h b (List.mem_of_getElem? hb)] at hrel
  cases hrun
  exact keccakFRun_det i o hrel

/-- **Running a circuit of Keccak call blocks gives its witness**: for every satisfying witness `w`,
the run from any `w0` that agrees with `w` on the inputs is `w` on every word. -/
theorem keccak_run_eq (c : Circuit) (h : ∀ b ∈ c.calls, b.co = keccakFCo) (inputs : List Nat)
    (ds : List Def) (hok : c.runOk keccakFns inputs ds = true) (pubIo : List (BitVec 64))
    (w w0 : Nat → BitVec 64) (hs : c.Sat pubIo w) (hw0 : ∀ i ∈ inputs, w0 i = w i) :
    ∀ k, k < c.base.numWords → c.run keccakFns ds w0 k = w k :=
  c.run_eq keccakFns (keccakFns_ok c h) inputs ds hok pubIo w w0 hs hw0

end Dsig.Compiler.SlabCall
