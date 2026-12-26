-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ObliviousDirectoryLookup

/-!
# Constructing a directory and its lookup requests

Rebuild the ordered keys using the directory's insertion operation. Follow a
successful account creation to the snapshot that its readers can open. For
the lookup, start from bit samples and form both public blocks using a common
opening. The statements about the request concern the integer relation, with
the proof transcript and its extraction outside that relation.
-/

set_option autoImplicit false

namespace PanZk.Zkvm.ObliviousDirectoryAccount

open Dsig (Digest50)
open PanZk.Zkvm.SolanaSquared (Config Backend L2State create_some get_put)

theorem mem_rebuilt_keys (k : Nat) (keys : List Nat) :
    k ∈ keys.foldr insertSortedKey [] ↔ k ∈ keys := by
  induction keys with
  | nil => exact Iff.rfl
  | cons x xs ih => rw [List.foldr_cons, mem_insertSortedKey, ih, List.mem_cons]

/-- Replaying the inserts in any order gives a strict chain, for every
interval and every list of distinct keys in its interior. -/
theorem rebuilt_keys_chain {lo hi : Nat} (lt : lo < hi) (keys : List Nat)
    (unique : keys.Nodup) (inside : ∀ k ∈ keys, lo < k ∧ k < hi) :
    ChainInBounds lo hi (keys.foldr insertSortedKey []) := by
  induction keys with
  | nil => exact lt
  | cons k ks ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    obtain ⟨left, right⟩ := inside k List.mem_cons_self
    exact insertSortedKey_chain (ih rest (fun x hx => inside x (List.mem_cons_of_mem _ hx)))
      left right (fun h => fresh ((mem_rebuilt_keys k ks).mp h))

theorem rebuilt_keys_sorted (keys : List Nat) (unique : keys.Nodup)
    (inside : ∀ k ∈ keys, 0 < k ∧ k < maxKey400) :
    SortedKeySet maxKey400 (keys.foldr insertSortedKey []) :=
  rebuilt_keys_chain maxKey400_pos keys unique inside

/-- The key and account are recovered from the kernel transition. The
premise here is successful creation in the ledger. Authenticating this
ledger against a particular settled root is a separate obligation. -/
theorem directory_creation_opens {P : Type} {cfg : Config} {be : Backend P}
    {before after : L2State} {vk : Digest50} {floor : Option Digest50} {n : Nat} {p : P}
    (view : DirState)
    (created : SolanaSquared.apply cfg be before
      (.create vk floor (dirStateCommit view) n p) = some after) :
    LightClientVerifiesLastProofDir after (cfg.home vk floor (dirStateCommit view) n)
      view.batchSeq view := by
  obtain ⟨port, _, _, _, rfl⟩ := create_some created
  refine ⟨⟨vk, floor, dirStateCommit view, port, 0⟩, ?_, rfl, rfl⟩
  rw [get_put, ite_eq_left rfl]

#tooth directory_wrong_batch_refused :
    ∀ (s : L2State) (home : Digest50) (view : DirState) (batch : BitVec 64),
      batch ≠ view.batchSeq → ¬ LightClientVerifiesLastProofDir s home batch view := by
  rintro s home view batch wrong ⟨_, _, _, same⟩
  exact wrong same.symm

#assert_std_axioms mem_rebuilt_keys rebuilt_keys_chain rebuilt_keys_sorted
#assert_std_axioms directory_creation_opens directory_wrong_batch_refused

end PanZk.Zkvm.ObliviousDirectoryAccount

namespace PanZk.Zkvm.ObliviousDirectoryLookup.Request

/-- Two independently supplied bits per coefficient. -/
def ternarySample (bits : Bool × Bool) : Int :=
  (if bits.1 then 1 else 0) - (if bits.2 then 1 else 0)

theorem ternarySample_checked (bits : Bool × Bool) :
    bitDifference (ternarySample bits) := by
  refine ⟨if bits.1 then 1 else 0, if bits.2 then 1 else 0, ?_, ?_, rfl⟩ <;>
    split <;> decide

theorem ternarySample_short (bits : Coeff → Bool × Bool) :
    short (fun i => ternarySample (bits i)) 1 :=
  fun i => bitDifference_short (ternarySample_checked (bits i))

variable {X : Type} (A : Matrices) (bits : X → Bool → Fin 3 → Coeff → Bool)
    (x : X) (j : Coeff) (neg : Bool)
    (r : Fin 3 → Coeff → Bool × Bool) (e : Bool → Fin 3 → Coeff → Bool × Bool)

def sampledOpening : Opening X :=
  { x, shift := j, neg
    r := fun k i => ternarySample (r k i)
    e := fun b k i => ternarySample (e b k i) }

/-- Use the same three blinding polynomials and signed rotation in both
blocks. Each row includes its own error polynomial before reduction. -/
def sampledRequest : Pair :=
  fun b k i =>
    (row (A b k) (fun l t => ternarySample (r l t)) i +
      monomial (signEncoding bits x b k) j neg i + ternarySample (e b k i)) % (q : Int)

theorem sampledRequest_checked :
    Checked A (signEncoding bits) (sampledRequest A bits x j neg r e)
      (sampledOpening x j neg r e) where
  r := fun k i => ternarySample_checked (r k i)
  e := fun b k i => ternarySample_checked (e b k i)
  linear := fun _ _ _ => rfl

theorem sampledRequest_valid :
    valid A (signEncoding bits) (sampledRequest A bits x j neg r e)
      (sampledOpening x j neg r e) :=
  checked_sound (signEncoding_short bits) (sampledRequest_checked A bits x j neg r e)

/-- Changing even one public coefficient invalidates this opening. -/
theorem sampledRequest_unique {other : Pair}
    (ok : valid A (signEncoding bits) other (sampledOpening x j neg r e)) :
    other = sampledRequest A bits x j neg r e := by
  funext b k i
  exact ok.2.2.2 b k i

/-- All four rounded-down centres pass at the largest stated CNF radius,
including the gain. The guard is tested on the residue modulo the odd q. -/
theorem four_centres_margin (m : Fin 4) :
    margin (m.val * q / 4) (radius 252 10 (q / (4 * 31 * inputBound))) := by
  revert m
  unfold margin
  decide

/-- Decoding any of these four signals recovers the original symbol
throughout that full radius. -/
theorem four_centres_decode (m : Fin 4) {d : Int}
    (small : d.natAbs ≤ radius 252 10 (q / (4 * 31 * inputBound))) :
    roundModP q 4 (addSignedModQ q (m.val * q / 4) d) = m.val := by
  have bounds : ∀ a : Fin 4, a.val * q / 4 < q ∧ roundModP q 4 (a.val * q / 4) = a.val :=
    by decide
  exact (margin_rounds_exactly (bounds m).1 (four_centres_margin m) small).trans (bounds m).2

#tooth directory_bucket_edge_refused : ¬ margin (q / 8) 1 := by
  unfold margin
  decide

#assert_std_axioms ternarySample_checked ternarySample_short
#assert_std_axioms sampledRequest_checked sampledRequest_valid sampledRequest_unique
#assert_std_axioms four_centres_margin four_centres_decode directory_bucket_edge_refused

end PanZk.Zkvm.ObliviousDirectoryLookup.Request
