-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ObliviousDirectoryLookup

/-!
# Constructing a directory and its lookup requests

Rebuild the ordered keys using the directory's insertion operation. Follow a
successful account creation to the snapshot that its readers can open. For
the lookup, start from bit samples and form the request from its opening; the
verifier that recomputes a request from its opening meets the extraction
obligation, and both rounding centres are clear at the largest radius. The
statements about the request concern the integer relation, with the proof
transcript and its extraction outside that relation.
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

variable {X : Type} (A : Mat) (H : X → Vec) (x : X)
    (r e : Fin 12 → Coeff → Bool × Bool)

def sampledOpening : Opening X :=
  { x
    r := fun j c => ternarySample (r j c)
    e := fun i c => ternarySample (e i c) }

/-- `B = A r + e + H x` modulo `2^64` for the sampled blinding vector and error. -/
def sampledRequest : Vec :=
  fun i c =>
    (apply A (fun j t => ternarySample (r j t)) i c + ternarySample (e i c) + H x i c) % (q : Int)

theorem sampledRequest_checked :
    Checked A H (sampledRequest A H x r e) (sampledOpening x r e) where
  r := fun j c => ternarySample_checked (r j c)
  e := fun i c => ternarySample_checked (e i c)
  linear := fun _ _ => rfl

theorem sampledRequest_valid :
    valid A H (sampledRequest A H x r e) (sampledOpening x r e) :=
  checked_sound (sampledRequest_checked A H x r e)

/-- The request is determined by its opening: changing one public coefficient invalidates it. -/
theorem sampledRequest_unique {other : Vec}
    (ok : valid A H other (sampledOpening x r e)) :
    other = sampledRequest A H x r e := by
  funext i c
  exact ok.2.2 i c

/-- The verifier that is handed the opening itself and recomputes the request from it, as the
Rust `VerifiedRequest::from_opening` does. -/
noncomputable def openingVerifier (B : Vec)
    (p : X × (Fin 12 → Coeff → Bool × Bool) × (Fin 12 → Coeff → Bool × Bool)) : Bool :=
  @decide (B = sampledRequest A H p.1 p.2.1 p.2.2) (Classical.propDecidable _)

/-- That verifier meets the extraction obligation of `admitted_request_sound`. -/
theorem openingVerifier_extracts (B : Vec)
    (p : X × (Fin 12 → Coeff → Bool × Bool) × (Fin 12 → Coeff → Bool × Bool))
    (h : openingVerifier A H B p = true) : ∃ w, Checked A H B w := by
  have same : B = sampledRequest A H p.1 p.2.1 p.2.2 :=
    @of_decide_eq_true _ (Classical.propDecidable _) h
  rw [same]
  exact ⟨_, sampledRequest_checked A H p.1 p.2.1 p.2.2⟩

/-- It admits every request made from sampled bits, so the obligation is met by a verifier that
accepts something. -/
theorem openingVerifier_admits :
    admit true true (openingVerifier A H) (sampledRequest A H x r e) (x, r, e) = true := by
  have h : openingVerifier A H (sampledRequest A H x r e) (x, r, e) = true :=
    @decide_eq_true _ (Classical.propDecidable _) rfl
  simp [admit, h]

/-- The premises of `lookup_correct` are met together. For a committee without subshares and
without smudges the radius is zero and every coefficient is clear, and the public key and the
unblinded coefficient are the ones their formulas give. -/
theorem lookup_premises_met (c : Coeff) :
    ∃ (pk : Vec) (u : Nat),
      (∀ j c', pk j c' % (q : Int) =
        ((sumQuorum (List.finRange 12) fun i => product (A i j) (keySum [] i) c') +
          errSum [] j c') % (q : Int)) ∧
      (u : Int) = (inner (sampledRequest A H x r e) (keySum []) c +
        (sumQuorum ([] : List Poly) fun p => p c) -
          inner (sampledOpening x r e).r pk c) % (q : Int) ∧
      clear u (radius ([] : List Subshare).length ([] : List Poly).length) := by
  have nn : ∀ v : Int, 0 ≤ v % (q : Int) := fun v => Int.emod_nonneg v (by decide)
  have r0 : radius ([] : List Subshare).length ([] : List Poly).length = 0 := rfl
  refine ⟨fun j c' => (sumQuorum (List.finRange 12) fun i => product (A i j) (keySum [] i) c') +
    errSum [] j c', Int.toNat ((inner (sampledRequest A H x r e) (keySum []) c +
      (sumQuorum ([] : List Poly) fun p => p c) - inner (sampledOpening x r e).r
        (fun j c' => (sumQuorum (List.finRange 12) fun i => product (A i j) (keySum [] i) c') +
          errSum [] j c') c) % (q : Int)), fun _ _ => rfl, Int.toNat_of_nonneg (nn _), ?_⟩
  apply (clear_def _ _).mpr
  rw [r0]
  omega

/-- The centres of the two rounding buckets are clear at the radius of the largest committee. -/
theorem centres_clear : clear 0 (radius 252 10) ∧ clear (2 ^ 63) (radius 252 10) :=
  ⟨(clear_def _ _).mpr (by decide), (clear_def _ _).mpr (by decide)⟩

/-- Either centre keeps its bit under any noise within that radius. -/
theorem centres_decode {d : Int} (small : d.natAbs ≤ radius 252 10) :
    roundBit (addSignedModQ q 0 d) = false ∧ roundBit (addSignedModQ q (2 ^ 63) d) = true :=
  ⟨(clear_rounds_exactly centres_clear.1 small).trans (by decide),
    (clear_rounds_exactly centres_clear.2 small).trans (by decide)⟩

/-- The guard refuses a coefficient on a rounding boundary or one below it, and without the guard
one unit of noise there changes the bit. -/
#tooth directory_boundary_refused :
    ¬ clear (2 ^ 62) 1 ∧ ¬ clear (2 ^ 62 - 1) 1 ∧ ¬ clear (3 * 2 ^ 62) 1 ∧
    clear (2 ^ 62 + 1) 1 ∧
    roundBit (2 ^ 62) = true ∧ roundBit (addSignedModQ q (2 ^ 62) (-1)) = false := by
  unfold clear
  decide +kernel

#assert_std_axioms ternarySample_checked ternarySample_short
#assert_std_axioms sampledRequest_checked sampledRequest_valid sampledRequest_unique
#assert_std_axioms openingVerifier_extracts openingVerifier_admits
#assert_std_axioms lookup_premises_met
#assert_std_axioms centres_clear centres_decode directory_boundary_refused

end PanZk.Zkvm.ObliviousDirectoryLookup.Request
