import Dsig.Sidecar.VerifierArith
import Dsig.ConcreteSecurity.Join

/-!
# `Dsig.Sidecar.TwoField` — a native-field proof checked by a binary node and the next native proof

A Solana slot's Ed25519 batch and its BLS epoch and certificate proofs are proofs of the
prime-field sidecar prover. The binary-field recursion does not compute in their field. The
*two-field deferral* splits their verifier in two:

* a **binary node** replays the hashing: the transcript that draws every challenge and the Merkle
  paths of the opened leaves, the Keccak-p[1600, 12] permutations the cycle already proves, and
  commits to the proof's field elements and the challenges as words;
* the **next native proof** carries the previous verifier's arithmetic as copies of
  `VerifierArith.circuit` over the same values;
* the **parity link** (`Dsig.Sidecar.ParityLinkSound.link_claim_sound`) ties the native proof's
  committed slots to the binary node's words.

A chain of slots then holds one native proof still to be checked, whatever its length.

## Statements

* `accepts`: **the model verifier** of a standalone sidecar proof, one definition whose halves are
  the hash part (`hash`) and the arithmetic part (`VerifierArith.Arith`) over the same reads, with
  the weights' meaning (`weights`) and the query phase's fold checks (`queries`) beside them.
* `two_field_step`: the binary node's claim, the next native proof's circuit holding on its
  committed input, and the link give `accepts` on the binary node's words.
* `deferral_count`: the same as a count of challenge tuples (`Join.join_union` over the binary
  receipt, the next native proof and the link): where all three accept and the model verifier
  rejects, one of them escapes, so such tuples number at most `Σ_i e_i · |other parts' tuples|`.

## Who discharges what

* `hash` is the binary node's statement. Its discharger is a verified cycle leaf whose
  Lean-emitted rows replay the sidecar transcript and the Merkle paths over its segment's words
  (`Start::Verified`, `Dsig.Verifier.LeafLay`), with the leaf's soundness
  (`CycleVerified.base_verified`) and the Keccak coprocessor's (`perm`, an assumption of every cycle
  theorem). Those rows are not emitted yet: no term instantiates `hash` today.
* The circuit holding is the next native proof's statement: its discharger is that proof's own
  soundness (GKR and BaseFold with Fiat-Shamir), the proof system's assumption, counted as `e 1`.
* The link: `ParityLinkSound.link_claim_sound` with its error, counted as `e 2`.
* `weights`: a computation of the receiver (or of a later claim on the circuit's fixed
  polynomials): the wiring by `Succinct.wiringMle_stack`, the input's known part and the pins by
  `Succinct.input_claim` and `pin_one`, `W_folded` by `Succinct.foldAll_term_le` / `_gt`.
* `queries`: the opening's query phase (each opened fiber folded by the round challenges with the
  domain's twiddles, compared along the rounds): not in `VerifierArith.circuit`; no discharger yet.

## What this discharges of `Solana.SlotReceiptJoin.receive_count`

`hsig` (part 2) and `hbls`, `hblsCount` (parts 0, 1) take each native proof's count as an
assumption because "the native-field prover has no Lean verifier". With the deferral, a part's
`acc` is no longer the Rust verifier: it is `accepts` on reads that a binary receipt, a native proof
and a link vouch for, and `deferral_count` bounds the tuples where those accept and `accepts` does
not. What stays assumed is the counted soundness of `accepts` itself: that a false statement passes
`accepts` on at most `e` challenge tuples (the sum-check rounds' and BaseFold's proximity errors with
Fiat-Shamir), and the same for the next native proof, which the chain carries forward as its one
outstanding proof. The BLS epoch and certificate proofs commit and open a key table
(`verify_committing_table`, `verify_on_table`): their model verifier is `accepts` with a second
opening's `openOk`.
-/

namespace Dsig.Sidecar.TwoField

open Dsig.Sidecar.VerifierArith Dsig.ConcreteSecurity.Join

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {q : Nat} [NeZero q]

/-- What the arithmetic half of a standalone sidecar proof's verifier reads: the GKR layers'
values, the weights `η, e0, kw, pw`, the opening's values. -/
structure Reads (q : Nat) where
  layers : List (LayerV q)
  eta : Fin q
  e0 : Fin q
  kw : Fin q
  pw : Fin q
  opening : OpenV q

/-- The reads at `VerifierArith.circuit`'s slots of a value assignment `V`. -/
def readsOf (V : Nat → Fin q) (sh : Shape) (s : OpenShape) : Reads q :=
  ⟨readLayers V 5 sh, V 1, V 2, V 3, V 4, readOpen V (openBase sh) s⟩

/-- **The model verifier of a standalone sidecar proof.** Its hash half `hash` (the transcript
drew the reads' challenges from the statement and the reads' messages, and every opened leaf is on
its Merkle path), its arithmetic half `Arith`, the weights' meaning `weights` and the query
phase's checks `queries`, all over the same reads. -/
def accepts (c2 c6 : Nat) (hash weights queries : Reads q → Prop) (x : Reads q) : Prop :=
  hash x ∧ Arith (Fin.ofNat q c2) (Fin.ofNat q c6) x.layers x.eta x.e0 x.kw x.pw x.opening ∧ weights x ∧ queries x

/-! ## Reads depend only on the circuit's input slots -/

/-- Two assignments that agree on `[lo, hi)`. -/
def Agree (V W : Nat → Fin q) (lo hi : Nat) : Prop := ∀ s, lo ≤ s → s < hi → V s = W s

theorem readPhase_congr {V W : Nat → Fin q} (cub : Bool) :
    ∀ (n b : Nat), Agree V W b (b + 5 * n) → readPhase V cub b n = readPhase W cub b n
  | 0, _, _ => rfl
  | n + 1, b, h => by
    simp only [readPhase]
    rw [h b (by omega) (by omega), h (b + 1) (by omega) (by omega), h (b + 2) (by omega) (by omega),
      h (b + 3) (by omega) (by omega), readPhase_congr cub n (b + 5) fun s h1 h2 => h s (by omega) (by omega)]

theorem readLayers_congr {V W : Nat → Fin q} :
    ∀ (sh : Shape) (b : Nat), Agree V W b (b + gkrSize sh) → readLayers V b sh = readLayers W b sh
  | [], _, _ => rfl
  | (n, cub) :: ls, b, h => by
    simp only [gkrSize, layerSize] at h
    simp only [readLayers, readLayer]
    rw [h b (by omega) (by omega), h (b + 1) (by omega) (by omega), h (b + 2) (by omega) (by omega),
      h (b + 3) (by omega) (by omega), h (b + 4) (by omega) (by omega), h (b + 5) (by omega) (by omega),
      h (b + 6) (by omega) (by omega),
      readPhase_congr cub n (b + 7) fun s h1 h2 => h s (by omega) (by omega),
      readPhase_congr cub n (b + 7 + 5 * n) fun s h1 h2 => h s (by omega) (by omega),
      readLayers_congr ls (b + layerSize n) fun s h1 h2 => h s (by simp only [layerSize] at h1; omega)
        (by simp only [layerSize] at h1 h2; omega)]

theorem readFinal_congr {V W : Nat → Fin q} :
    ∀ (L f : Nat), Agree V W f (f + 2 * L) → readFinal V f L = readFinal W f L ∧ readWf V f L = readWf W f L
  | 0, _, _ => ⟨rfl, rfl⟩
  | L + 1, f, h => by
    have ih := readFinal_congr L (f + 2) fun s h1 h2 => h s (by omega) (by omega)
    simp only [readFinal, readWf, ih.1, ih.2, h f (by omega) (by omega), h (f + 1) (by omega) (by omega), and_self]

theorem readOpen_congr {V W : Nat → Fin q} (o : Nat) (s : OpenShape)
    (h : Agree V W o (o + 3 + 5 * (s.fold0 + s.rounds) + 2 * s.finalLen)) : readOpen V o s = readOpen W o s := by
  have hf := readFinal_congr s.finalLen (o + 3 + 5 * (s.fold0 + s.rounds)) fun x h1 h2 => h x (by omega) (by omega)
  simp only [readOpen, hf.1, hf.2, h o (by omega) (by omega), h (o + 1) (by omega) (by omega),
    readPhase_congr false s.fold0 (o + 3) fun x h1 h2 => h x (by omega) (by omega),
    readPhase_congr false s.rounds (o + 3 + 5 * s.fold0) fun x h1 h2 => h x (by omega) (by omega)]

/-- The reads are those of the circuit's input slots `1 .. inSize - 1`. -/
theorem readsOf_congr {V W : Nat → Fin q} (sh : Shape) (s : OpenShape) (h : Agree V W 1 (inSize sh s)) :
    readsOf V sh s = readsOf W sh s := by
  unfold inSize openBase at h
  simp only [readsOf, h 1 (by omega) (by omega), h 2 (by omega) (by omega), h 3 (by omega) (by omega),
    h 4 (by omega) (by omega),
    readLayers_congr sh 5 fun x h1 h2 => h x (by omega) (by omega),
    readOpen_congr (openBase sh) s fun x h1 h2 => h x (by unfold openBase at h1; omega) (by unfold openBase at h1 h2; omega)]

/-! ## The step -/

/-- **The two-field step.** `w` is the binary node's words, `V` the next native proof's committed
input. If the binary node's claim `hash` holds of the reads its words carry (`hrows`), the next
native proof's circuit holds on `V` (`hnext`), and the link makes `V` equal to `w` on the circuit's
input slots (`hlink`), then the model verifier of the previous native proof accepts those reads,
given the weights' meaning (`hweights`) and the query phase (`hqueries`).

Dischargers: `hrows` the binary leaf's emitted rows with the cycle's soundness (rows not emitted
yet); `hnext` the next native proof's soundness (the proof system's assumption); `hlink`
`ParityLinkSound.link_claim_sound`; `hweights` the receiver's evaluation of the closed forms
(`Succinct`); `hqueries` the opening's query-phase checks (no circuit yet). -/
theorem two_field_step (c2 c6 : Nat) (sh : Shape) (s : OpenShape) (hash weights queries : Reads q → Prop)
    (V w : Nat → Fin q) (hrows : hash (readsOf w sh s)) (hnext : (circuit q c2 c6 sh s).Holds V)
    (hlink : Agree V w 1 (inSize sh s)) (hweights : weights (readsOf w sh s)) (hqueries : queries (readsOf w sh s)) :
    accepts c2 c6 hash weights queries (readsOf w sh s) := by
  refine ⟨hrows, ?_, hweights, hqueries⟩
  rw [← readsOf_congr sh s hlink]
  exact circuit_sound c2 c6 sh s V hnext

/-! ## The count -/

open Classical in
/-- **The deferral, counted.** Three parts with challenge lists `Ss`: `0` the binary receipt, `1`
the next native proof, `2` the link's challenges; on tuple `t` the binary node carries words `w t`
and the native proof commits `V t`. Each part escapes (`esc i`) when it accepts and its claim is
false: `hash` (with the weights and queries) of the words' reads, the circuit holding on `V t`, the
link's equality. If each part escapes on at most `e i` of its own challenges however the others
fall (`hesc`: the binary receipt's count from the cycle's soundness, the native proof's from its
proof system, the link's from `ParityLinkSound`), then the tuples on which all three accept and
the model verifier rejects the words' reads number at most `Σ_i e i · size (Ss.eraseIdx i)`:
`join_union` with `I = [0, 1, 2]`, its cover by `two_field_step`. -/
theorem deferral_count {β : Type} (c2 c6 : Nat) (sh : Shape) (s : OpenShape) (hash weights queries : Reads q → Prop)
    (Ss : List (List β)) (hk : Ss.length = 3) (acc : Nat → List β → Bool) (w V : List β → Nat → Fin q)
    (e : Nat → Nat)
    (hesc : ∀ i ∈ [0, 1, 2], ∀ r ∈ joint (Ss.eraseIdx i), (part Ss i).countP (fun c =>
      let t := r.insertIdx i c
      acc i t && !decide (if i = 0 then hash (readsOf (w t) sh s) ∧ weights (readsOf (w t) sh s) ∧ queries (readsOf (w t) sh s)
        else if i = 1 then (circuit q c2 c6 sh s).Holds (V t) else Agree (V t) (w t) 1 (inSize sh s))) ≤ e i) :
    (joint Ss).countP (fun t => allAccept 3 acc t && !decide (accepts c2 c6 hash weights queries (readsOf (w t) sh s))) ≤
      e 0 * size (Ss.eraseIdx 0) + e 1 * size (Ss.eraseIdx 1) + e 2 * size (Ss.eraseIdx 2) := by
  have := join_union Ss (fun i t => acc i t && !decide (if i = 0 then hash (readsOf (w t) sh s) ∧ weights (readsOf (w t) sh s) ∧
      queries (readsOf (w t) sh s) else if i = 1 then (circuit q c2 c6 sh s).Holds (V t) else Agree (V t) (w t) 1 (inSize sh s)))
    [0, 1, 2] e (fun i hi => by simp at hi; omega) hesc
    (fun t => allAccept 3 acc t && !decide (accepts c2 c6 hash weights queries (readsOf (w t) sh s))) (fun t _ hb => by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hb
      obtain ⟨ha, hrej⟩ := hb
      unfold allAccept at ha
      have a0 := List.all_eq_true.mp ha 0 (by simp)
      have a1 := List.all_eq_true.mp ha 1 (by simp)
      have a2 := List.all_eq_true.mp ha 2 (by simp)
      by_cases h0 : hash (readsOf (w t) sh s) ∧ weights (readsOf (w t) sh s) ∧ queries (readsOf (w t) sh s)
      · by_cases h1 : (circuit q c2 c6 sh s).Holds (V t)
        · by_cases h2 : Agree (V t) (w t) 1 (inSize sh s)
          · exact absurd (two_field_step c2 c6 sh s hash weights queries (V t) (w t) h0.1 h1 h2 h0.2.1 h0.2.2) hrej
          · simp [a2, h2]
        · simp [a1, h1]
      · simp [a0, h0])
  simpa [Nat.add_assoc] using this

end Dsig.Sidecar.TwoField
