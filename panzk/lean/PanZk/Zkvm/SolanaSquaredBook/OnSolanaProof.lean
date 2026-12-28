-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaRun
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaAbsorb

/-!
# The five record regions as one extension

The entry supplies the two checked headers, an aligned array, a count and
the padding check. The records come from the execution of the put loop.
The comparison with the sponge output uses the same array. The active
custody book has to install these sources and make the calls before it
can use this result.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.Keep

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.MlDsaBook (spongeC arrBytes arrBytes_getD)
open PanZk.WitnessedCall.Quorum (padWith)

set_option autoImplicit false

def sources : List SemSrc :=
  [treeSrcAt placeIds "ssq_span_tree", nestSrcAt placeIds "ssq_span_nest",
   loneSrcAt placeIds "ssq_span_lone", runSrc, absorbSrc]

variable {H : Comp} {Q : Asked} {mem : Heap}

theorem regions {book : SemBook} {sp : SpongeRel} {K : BookContracts book}
    (hs : IsComp H Q sp) (hp : MlDsaBook.IsPerm sp) (ids : PlaceContracts H Q placeIds K)
    (loop : K 22 = runC H Q) (hash : K 23 = spongeC) :
    ∀ src ∈ sources, RegionSatisfiesContract book sp K src := by
  intro src h
  simp only [sources, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact tree_paid_at ids ids _
  · exact nest_paid_at hs ids ids _
  · exact lone_paid_at hs ids ids _
  · exact run_region hs ids loop
  · exact absorb_region hp K hash

/-- The same header opening as the ledger, with the four non-account
blocks in wire order. -/
def Header (H : Comp) (Q : Asked) (root a d r c m : Dg) : Prop :=
  ChainIn H Q Dg.zero [a, d, c] ∧ ChainIn H Q Dg.zero [chain H [a, d, c], r, m] ∧
    root = chain H [chain H [a, d, c], r, m]

def initCarry (acc : Dg) (flags witness : Word) : List Word :=
  acc.words ++ Dg.zero.words ++ [flags, 0#64, witness]

/-- With an empty list the account root is unchanged. Nonempty lists
require the checked loop at the start of the record section. -/
def Updated (H : Comp) (Q : Asked) (mem : Heap) (p n : Word) (a b : Dg) : Prop :=
  if n = 0#64 then a = b else
    ∃ witness ret, runC H Q mem (p + 8#64) n (initCarry a (p + 8#64 + w64 (12 * n.toNat)) witness) ret ∧
      recAt mem ret = b

theorem Updated.run {p n : Word} {a b : Dg} (ok : Updated H Q mem p n a b) :
    Run H Q mem (p + 8#64) (p + 8#64 + w64 (12 * n.toNat)) 0#64 n.toNat a Dg.zero b := by
  unfold Updated at ok
  split at ok
  · rename_i zero
    subst n
    subst b
    exact ⟨[], rfl, trivial, rfl, by simp [Rising], .nil _⟩
  · obtain ⟨witness, ret, run, rfl⟩ := ok
    exact run

/-- Result needed for the last 32 bytes of the joint opening. Padding
is checked on the actual heap slice, including for zero changed keys. -/
theorem shown_of_runs {pre post a b d₀ r₀ c₀ m₀ : Dg} {p n blocks out ret : Word}
    (even : p.toNat % 2 = 0) (first : Header H Q pre a d₀ r₀ c₀ m₀)
    (last : Header H Q post b (recAt mem p) (recAt mem (p + 2#64)) (recAt mem (p + 4#64)) (recAt mem (p + 6#64)))
    (updates : Updated H Q mem p n a b) (hash : spongeC mem p blocks (carry out) ret)
    (size : (128 + 193 * n.toNat) / 136 + 1 = blocks.toNat)
    (padding : arrBytes mem p (136 * blocks.toNat) = padWith 1 136 (arrBytes mem p (128 + 193 * n.toNat))) :
    ∃ es d r c m, es.length = n.toNat ∧ Shown H Q pre post es d r c m ∧
      arrBytes mem p (128 + 193 * n.toNat) = keptBytes d r c m es ∧
      dgOfBytes (arrBytes mem (out + w64 (11 * (blocks.toNat - 1))) 32) = kept d r c m es := by
  obtain ⟨es, length, rising, puts, bytes⟩ := updates.run.stream even n.isLt
  refine ⟨es, _, _, _, _, length, ⟨a, d₀, r₀, c₀, m₀, b, first.1, first.2.1, first.2.2, puts, rising, last⟩, bytes, ?_⟩
  rw [bytes] at padding
  symm
  apply absorbed hash _ _ _ _ es puts.six (by rw [length]; exact size)
  intro i hi
  rw [← padding, arrBytes_getD _ _ _ _ hi]

#assert_std_axioms regions Updated.run shown_of_runs

end PanZk.Zkvm.SolanaSquared.Book.Keep
