-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningQueryDraw

/-!
# The last coin of the actual bound verifier

Retain the duplex just before absorbing the nonce. The first permutation
input of the terminal squeeze is computed from that state, including any
pending words. No acceptance, freshness or extraction premise is needed
for this equality.
-/
namespace Dsig.Spine.OpeningFs.Query
open Dsig.Emit Dsig.Emit.Duplex Dsig.Spine.FiatShamir Dsig.Spine.BinPcsVerify
open Dsig.Spine.OpeningIop
open Dsig.Spine.FiatShamir.Lazy (S)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false
set_option maxHeartbeats 600000

def beforeNonce [Permutation] (ms : MerkleSuite) (r : Row) (pf : Proof) (t : Transcript) :=
  let t := pf.lanes.foldl (fun t s => t.absorbExts s) (bindBound t)
  let (_, t) := t.challengeExt
  let (_, t) := t.challengeExt
  let (_, t) := foldStages ms.db pf r.folds.length r.folds 0 0 t
  let (_, t) := runRounds (tailRound pf) (totalFolds r) r.finalVars (t.absorbExts pf.final)
  t

def lastCoin [Permutation] (r : Row) (pf : Proof) (t : Transcript) :=
  let (w, t) := (t.absorbWord pf.nonce).drawWord
  OpCoin.query w (sampleQueries (bits r) r.queries t).1

theorem decompose [Permutation] (ms : MerkleSuite) (r : Row) (pf : Proof) (t : Transcript) :
    let c := coinsBound ms r pf t
    OpCoin.query c.powWord c.qIdx = lastCoin r pf (beforeNonce ms r pf t) := by
  unfold coinsBound coinsFrom beforeNonce lastCoin bits
  dsimp only

private def IsD (t : Transcript) := ∃ d, t = Transcript.duplex d

private theorem foldD {α : Type} (xs : List α) (f : Transcript → α → Transcript)
    (step : ∀ t x, IsD t → IsD (f t x)) (t : Transcript) (ht : IsD t) :
    IsD (xs.foldl f t) := by
  induction xs generalizing t with
  | nil => exact ht
  | cons x xs ih => exact ih _ (step t x ht)

section
variable [Permutation]

private theorem wordD (t : Transcript) (w : Nat) (ht : IsD t) : IsD (t.absorbWord w) := by
  obtain ⟨d, rfl⟩ := ht
  exact ⟨_, rfl⟩

private theorem wordsD (t : Transcript) (ws : List Nat) (ht : IsD t) :
    IsD (t.absorbWords ws) := foldD _ _ wordD _ ht

private theorem extD (t : Transcript) (a : Dsig.BinField.BinExt320) (ht : IsD t) :
    IsD (t.absorbExt a) := wordsD _ _ ht

private theorem extsD (t : Transcript) (as : List Dsig.BinField.BinExt320) (ht : IsD t) :
    IsD (t.absorbExts as) := foldD _ _ extD _ ht

private theorem challengeD (t : Transcript) (ht : IsD t) : IsD t.challengeExt.2 := by
  obtain ⟨d, rfl⟩ := ht
  exact ⟨_, rfl⟩

omit [Permutation] in
private theorem runD (f : Nat → Transcript → (Dsig.BinField.BinExt320 × Dsig.BinField.BinExt320) × Transcript)
    (hf : ∀ i t, IsD t → IsD (f i t).2)
    (i n : Nat) (t : Transcript) (ht : IsD t) : IsD (runRounds f i n t).2 := by
  induction n generalizing i t with
  | zero => exact ht
  | succ n ih =>
    rw [runRounds]
    dsimp only
    exact ih (i+1) _ (hf i t ht)

private theorem stagesD (db : Nat) (pf : Proof) (n : Nat) (ks : List Nat)
    (s i : Nat) (t : Transcript) (ht : IsD t) :
    IsD (foldStages db pf n ks s i t).2 := by
  induction ks generalizing s i t with
  | nil => exact ht
  | cons k ks ih =>
    have rnd (j : Nat) (u : Transcript) (h : IsD u) : IsD (foldRound pf j u).2 := by
      unfold foldRound
      simp only
      exact challengeD _ (challengeD _ (extsD _ _ (extsD _ _ h)))
    have hu := runD (foldRound pf) rnd i k t ht
    rw [foldStages]
    generalize runRounds (foldRound pf) i k t = z at hu ⊢
    obtain ⟨_, u⟩ := z
    let w := if s+1 < n then u.absorbDigest db (pf.roots.getD s []) else u
    have hw : IsD w := by
      unfold w
      split
      · exact wordsD _ _ hu
      · exact hu
    have hv := ih (s+1) (i+k) w hw
    dsimp only
    generalize foldStages db pf n ks (s+1) (i+k) w = v at hv ⊢
    cases v
    exact hv

private theorem statementD (r : Row) (out : Output) : IsD (stmtTranscript r out) := by
  let ms := MerkleSuite.turboShake r.target.digestBytes
  have first : IsD (Transcript.new []) := ⟨_, rfl⟩
  have h := wordD _ out.claims.length (wordsD _ (descriptorWords ms r) (wordsD _ out.pre first))
  have body := foldD out.claims (fun t cl => (t.absorbExts cl.1).absorbExt cl.2)
    (fun u cl hu => extD _ cl.2 (extsD u cl.1 hu)) _ h
  exact wordsD _ _ (wordsD _ [] body)

theorem beforeNonce_duplex (r : Row) (out : Output) :
    ∃ d, beforeNonce (.turboShake r.target.digestBytes) r out.pf (stmtTranscript r out) =
      Transcript.duplex d := by
  let ms := MerkleSuite.turboShake r.target.digestBytes
  have hb : IsD (bindBound (stmtTranscript r out)) := by
    obtain ⟨_, h⟩ := statementD r out
    rw [h]
    exact ⟨_, rfl⟩
  have hl := foldD out.pf.lanes _ extsD _ hb
  have hf := stagesD ms.db out.pf r.folds.length r.folds 0 0 _ (challengeD _ (challengeD _ hl))
  have rnd (j : Nat) (u : Transcript) (h : IsD u) : IsD (tailRound out.pf j u).2 := by
    unfold tailRound
    simp only
    exact challengeD _ (extsD _ _ h)
  have he := runD _ rnd (totalFolds r) r.finalVars _ (extsD _ out.pf.final hf)
  unfold beforeNonce
  simp only
  exact he
end

/-- The terminal input is obtained from the transcript itself. -/
def terminalInput (r : Row) (out : Output) (p : S → S) : S :=
  letI := Permutation.of p
  match beforeNonce (.turboShake r.target.digestBytes) r out.pf (stmtTranscript r out) with
  | .duplex d => input (absorb d (UInt64.ofNat out.pf.nonce))
  | .chain _ => {}

theorem coinsBound_terminal (r : Row) (out : Output) (p : S → S) :
    let c := coinsBoundP p (.turboShake r.target.digestBytes) r out.pf
      (@stmtTranscript (Permutation.of p) r out)
    OpCoin.query c.powWord c.qIdx = terminal r p (terminalInput r out p) := by
  letI := Permutation.of p
  refine (decompose (.turboShake r.target.digestBytes) r out.pf (stmtTranscript r out)).trans ?_
  obtain ⟨d, hd⟩ := beforeNonce_duplex r out
  unfold terminalInput
  rw [hd]
  exact nonce_terminal r d out.pf.nonce

#assert_std_axioms decompose beforeNonce_duplex coinsBound_terminal
end Dsig.Spine.OpeningFs.Query
