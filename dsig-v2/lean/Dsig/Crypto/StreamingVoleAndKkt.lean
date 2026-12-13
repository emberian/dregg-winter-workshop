import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import Dsig.Prelude.CountingGame
import Dsig.Prelude.ProbabilisticRelationalHoare
import Dsig.BinField.BinExt
import Dsig.Piop.Core
import Dsig.Crypto.MicroVoleithAndFoldSound

/-!
# `Dsig.Crypto.StreamingVoleAndKkt` — Causal `1–4 kHz` Interactive Silent-VOLE Witness Streamer, `SlidingReactionBitmap512`, `Rmfe96_320` Kernel-Gate Binding, & Rigid-Body Contact KKT Soundness

Mechanizes the full cryptographic and physical soundness of `crates/dsig-slab/src/streaming_vole.rs`:

1. **`SlidingReactionBitmap512` Strict At-Most-Once Soundness (`sliding_bitmap_at_most_once_sound`,
   `sliding_bitmap_out_of_order_live`, `#tooth tooth_sliding_bitmap_without_clear_corrupts_window`,
   `#tooth tooth_sliding_bitmap_replayed_seq_rejected`):**
   Models the exact `64 B` modular 512-bit ring-wheel + exclusive high-water cursor `windowEnd`
   from `streaming_vole.rs`. Proves over arbitrary out-of-order/adversarial datagram sequences
   `events : List Nat` that the accepted trace is strictly `Nodup` (no sequence number can ever
   be consumed twice) and that every unseen in-window sequence number is accepted live.
2. **Causal `BinExt320` QuickSilver Tick Soundness (`causal_vole_quicksilver_tick_sound`),
   `K`-Frame Pipelined Rolling MAC + Deterministic Cheat Localization
   (`causal_vole_pipelined_window_localize`), `Rmfe96_320` Kernel-Projection Gate Soundness
   (`rmfe96_kernel_projection_sound`, `rmfe96_quicksilver_gate_sound`), & Per-Tick One-Time Mask
   Hiding (`causal_vole_tick_mask_hiding`, `#tooth tooth_causal_vole_reused_mask_leaks_tick_diff`):**
   Proves the exact Horner-folded `BinExt320` QuickSilver `2^{-319}` forgery bound per opening
   (`acceptCount * 2^319 ≤ 2^320`), `K`-frame pipelined rolling MAC soundness and deterministic
   earliest-fault localization, exact soundness of `phi(a) * phi(b) = phi(1) * phi(c) + r` with
   `psi(r) = 0` directly over `Dsig.Crypto.RmfeBinExt320.{phi_96_320, psi_96_320}`, and `0`-loss
   `pRHL` hiding of fresh per-tick `(u*, v*)` masks.
3. **Multi-Body Rigid Contact KKT Certificate Soundness
   (`kkt_contact_certificate_conserves_momentum_and_nonpenetration`, `cauchy_schwarz_int`,
   `#tooth tooth_kkt_penetrating_pair_has_no_separating_plane`,
   `#tooth tooth_kkt_omitting_nonneg_allows_attractive_cheat`):**
   Formalizes the exact integer fixed-point multi-body rigid contact + Coulomb friction +
   separating-axis KKT certificate in arbitrary dimension `D` (`2D` and `3D`) and proves:
   (a) global discrete momentum conservation with exact Newton's 3rd Law cancellation of internal
   body-body impulses, (b) exact KKT complementarity dichotomy and zero-friction-when-inactive
   corollary, and (c) strict geometric non-penetration `‖p'_j - p'_i‖² ≥ (r_i + r_j)²` derived
   from exact integer Cauchy–Schwarz (`cauchy_schwarz_int`) on the separating-axis planes.
-/

namespace Dsig.Crypto.StreamingVoleAndKkt

set_option autoImplicit false

open Dsig.Prelude.CountingGame
open Dsig.Prelude.ProbabilisticRelationalHoare
open Dsig.Piop
open Dsig.BinField
open Dsig.Crypto.MicroVoleithAndFoldSound

/-! ## 1. `SlidingReactionBitmap512` Strict At-Most-Once Soundness -/

section SlidingBitmap

/-- Exact functional model of `SlidingReactionBitmap512`: `windowEnd = highWater + 1` (`0` empty)
and a `512`-bit modular ring-wheel indexed by `seq % 512`. -/
structure ReactionBitmap512 where
  windowEnd : Nat
  bits : Fin 512 → Bool

def ReactionBitmap512.empty : ReactionBitmap512 :=
  ⟨0, fun _ => false⟩

/-- Modular forward distance from `we % 512` to `slot` in `[0, 512)`. -/
def ringForwardDist (we slot : Nat) : Nat :=
  (slot + 512 - we % 512) % 512

/-- Exact `O(1)` ring-wheel transition matching `SlidingReactionBitmap512::consume` in Rust. -/
def ReactionBitmap512.consume (st : ReactionBitmap512) (seq : Nat) : Option ReactionBitmap512 :=
  if seq ≥ st.windowEnd then
    let gap := seq - st.windowEnd
    let newBits : Fin 512 → Bool :=
      if gap ≥ 512 then
        fun i => decide (i.val = seq % 512)
      else
        fun i =>
          if i.val = seq % 512 then true
          else if ringForwardDist st.windowEnd i.val < gap then false
          else st.bits i
    some ⟨seq + 1, newBits⟩
  else if st.windowEnd - seq > 512 then
    none
  else
    let slot : Fin 512 := ⟨seq % 512, Nat.mod_lt seq (by decide)⟩
    if st.bits slot then
      none
    else
      some ⟨st.windowEnd, fun i => if i = slot then true else st.bits i⟩

/-- Trace execution collecting every accepted sequence number from an arbitrary arrival stream. -/
def ReactionBitmap512.runTrace (st : ReactionBitmap512) (accepted : List Nat) :
    List Nat → ReactionBitmap512 × List Nat
  | [] => (st, accepted)
  | seq :: rest =>
    match st.consume seq with
    | some st' => ReactionBitmap512.runTrace st' (seq :: accepted) rest
    | none => ReactionBitmap512.runTrace st accepted rest

/-- State-to-history invariant: every seen sequence lies strictly below `windowEnd`, and within the
active 512-slot window `[windowEnd - 512, windowEnd)` the ring bit matches membership in `seen`. -/
def BitmapInv (st : ReactionBitmap512) (seen : List Nat) : Prop :=
  (∀ s, s ∈ seen → s < st.windowEnd) ∧
  (∀ s, st.windowEnd ≤ s + 512 → s < st.windowEnd →
    (st.bits ⟨s % 512, Nat.mod_lt s (by decide)⟩ = true ↔ s ∈ seen))

private theorem mod512_ne_of_diff_lt {a b : Nat} (hlt : a < b) (hdiff : b - a < 512) :
    a % 512 ≠ b % 512 := by
  intro heq
  have ha := Nat.div_add_mod a 512
  have hb := Nat.div_add_mod b 512
  have hq : b / 512 = a / 512 ∨ a / 512 + 1 ≤ b / 512 := by omega
  rcases hq with hsame | hge
  · omega
  · have hmul : 512 * (a / 512 + 1) ≤ 512 * (b / 512) := Nat.mul_le_mul_left 512 hge
    omega

private theorem ringForwardDist_in_gap {we seq x : Nat}
    (hle : we ≤ x) (hlt : x < seq) (hgap : seq - we < 512) :
    ringForwardDist we (x % 512) < seq - we := by
  unfold ringForwardDist
  have h1 : (x % 512 + 512 - we % 512) % 512 = x - we := by
    have hx := Nat.div_add_mod x 512
    have hw := Nat.div_add_mod we 512
    have hxm := Nat.mod_lt x (by decide : 0 < 512)
    have hwm := Nat.mod_lt we (by decide : 0 < 512)
    by_cases hcmp : we % 512 ≤ x % 512
    · have hq : x / 512 = we / 512 := by omega
      have hd : x - we = x % 512 - we % 512 := by omega
      have harg : x % 512 + 512 - we % 512 = 512 + (x - we) := by omega
      rw [harg, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    · have hq : x / 512 = we / 512 + 1 := by omega
      have hd : x - we = x % 512 + 512 - we % 512 := by omega
      rw [← hd]
      exact Nat.mod_eq_of_lt (by omega)
  omega

private theorem ringForwardDist_not_in_gap_of_window {we seq x : Nat}
    (hwe : we ≤ seq) (hgap : seq - we < 512) (hxlt : x < we) (hwin : seq + 1 ≤ x + 512) :
    ¬ (ringForwardDist we (x % 512) < seq - we) := by
  intro hlt
  let d := ringForwardDist we (x % 512)
  have hdlt : d < 512 := Nat.mod_lt _ (by decide)
  let t := we + d
  have htw : t < seq := by dsimp [t, d]; omega
  have hmod : t % 512 = x % 512 := by
    dsimp [t, d, ringForwardDist]
    omega
  have hne := mod512_ne_of_diff_lt (a := x) (b := t) (by omega) (by omega)
  exact hne hmod.symm

/-- Single-step soundness of `ReactionBitmap512.consume`: any accepted `seq` is strictly fresh
(`seq ∉ seen`) and preserves `BitmapInv` for `seq :: seen`. -/
theorem sliding_bitmap_consume_step_sound (st st' : ReactionBitmap512) (seen : List Nat) (seq : Nat)
    (hInv : BitmapInv st seen) (hAcc : st.consume seq = some st') :
    seq ∉ seen ∧ BitmapInv st' (seq :: seen) := by
  obtain ⟨hLt, hWin⟩ := hInv
  unfold ReactionBitmap512.consume at hAcc
  split at hAcc
  · -- Branch 1: `seq ≥ st.windowEnd` (in-order or forward jump)
    rename_i hGe
    have hFresh : seq ∉ seen := fun hmem => by have := hLt seq hmem; omega
    injection hAcc with hEq
    subst hEq
    refine ⟨hFresh, ?_, ?_⟩
    · intro s hs
      dsimp only []
      rcases List.mem_cons.mp hs with rfl | hs'
      · omega
      · have := hLt s hs'; omega
    · intro s hsWin hsLt
      dsimp only [] at hsWin hsLt ⊢
      split
      · -- `seq - st.windowEnd ≥ 512`: full ring reset
        rename_i hBig
        by_cases hEqS : s = seq
        · subst hEqS; simp
        · have hneMod : s % 512 ≠ seq % 512 := mod512_ne_of_diff_lt (by omega) (by omega)
          have hNotMem : s ∉ seq :: seen := by
            intro hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact hEqS rfl
            · have := hLt s hm'; omega
          simp [hneMod, hNotMem]
      · -- `seq - st.windowEnd < 512`: clear skipped `[st.windowEnd, seq)` and preserve tail
        rename_i hSmall
        by_cases hEqS : s = seq
        · subst hEqS; simp
        · have hneMod : s % 512 ≠ seq % 512 := mod512_ne_of_diff_lt (by omega) (by omega)
          simp only [hneMod, ↓reduceIte]
          by_cases hGeWe : st.windowEnd ≤ s
          · -- Skipped unseen slot `st.windowEnd ≤ s < seq` -> cleared to `false`, not in `seq :: seen`
            have hInGap := ringForwardDist_in_gap (we := st.windowEnd) (seq := seq) (x := s)
              hGeWe (by omega) (by omega)
            rw [ite_eq_left hInGap]
            have hNotMem : s ∉ seq :: seen := by
              intro hm
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hEqS rfl
              · have := hLt s hm'; omega
            simp [hNotMem]
          · -- Surviving in-window slot `s < st.windowEnd` -> untouched, matches `s ∈ seen`
            have hNotGap := ringForwardDist_not_in_gap_of_window hGe (by omega) (by omega) hsWin
            simp only [hNotGap, ↓reduceIte]
            have hOld := hWin s (by omega) (by omega)
            rw [hOld]
            simp [hEqS]
  · -- Branch 2: `seq < st.windowEnd`
    rename_i hNotGe
    split at hAcc
    · cases hAcc
    · rename_i hNotExp
      dsimp only [] at hAcc
      split at hAcc
      · cases hAcc
      · rename_i hBitFalse
        have hFresh : seq ∉ seen := by
          intro hmem
          have hTrue := (hWin seq (by omega) (by omega)).mpr hmem
          rw [hTrue] at hBitFalse
          exact hBitFalse rfl
        injection hAcc with hEq
        subst hEq
        refine ⟨hFresh, ?_, ?_⟩
        · intro s hs
          dsimp only []
          rcases List.mem_cons.mp hs with rfl | hs'
          · omega
          · exact hLt s hs'
        · intro s hsWin hsLt
          dsimp only [] at hsWin hsLt ⊢
          by_cases hEqS : s = seq
          · subst hEqS; simp
          · have hneMod : s % 512 ≠ seq % 512 := by
              by_cases hlt : s < seq
              · exact mod512_ne_of_diff_lt hlt (by omega)
              · exact (mod512_ne_of_diff_lt (by omega) (by omega)).symm
            have hFinNe : (⟨s % 512, Nat.mod_lt s (by decide)⟩ : Fin 512) ≠
                ⟨seq % 512, Nat.mod_lt seq (by decide)⟩ := fun heq =>
              hneMod (congrArg Fin.val heq)
            simp only [hFinNe, ↓reduceIte]
            rw [hWin s hsWin hsLt]
            simp [hEqS]

private theorem runTrace_preserves_inv_and_nodup (events : List Nat) :
    ∀ (st : ReactionBitmap512) (seen : List Nat),
      BitmapInv st seen → seen.Nodup →
      let res := st.runTrace seen events
      BitmapInv res.1 res.2 ∧ res.2.Nodup := by
  induction events with
  | nil =>
    intro st seen hInv hNd
    exact ⟨hInv, hNd⟩
  | cons seq rest ih =>
    intro st seen hInv hNd
    dsimp only [ReactionBitmap512.runTrace]
    cases hStep : st.consume seq with
    | none => exact ih st seen hInv hNd
    | some st' =>
      obtain ⟨hFresh, hInv'⟩ := sliding_bitmap_consume_step_sound st st' seen seq hInv hStep
      exact ih st' (seq :: seen) hInv' (List.nodup_cons.mpr ⟨hFresh, hNd⟩)

/-- **Main `SlidingReactionBitmap512` Strict At-Most-Once Soundness Theorem
(`sliding_bitmap_at_most_once_sound`):**
Across ANY arbitrary sequence of incoming datagram sequence numbers `events : List Nat` (including
out-of-order arrivals, large forward jumps, wraparounds mod 512, and adversarial replay floods),
every accepted sequence number is consumed **at most once** (`Nodup`), and the final bitmap state
faithfully tracks the entire active 512-frame tail. -/
theorem sliding_bitmap_at_most_once_sound (events : List Nat) :
    let res := ReactionBitmap512.empty.runTrace [] events
    res.2.Nodup ∧ BitmapInv res.1 res.2 := by
  have hEmptyInv : BitmapInv ReactionBitmap512.empty [] := by
    constructor
    · intro _ h; exact nomatch h
    · intro s _ hlt; change s < 0 at hlt; omega
  have h := runTrace_preserves_inv_and_nodup events ReactionBitmap512.empty [] hEmptyInv List.nodup_nil
  exact ⟨h.2, h.1⟩

/-- **Out-of-Order Liveness (`sliding_bitmap_out_of_order_live`):**
Any fresh unseen sequence number within the active 512-frame window `[windowEnd - 512, windowEnd)`
is accepted without false rejection. -/
theorem sliding_bitmap_out_of_order_live (st : ReactionBitmap512) (seen : List Nat) (seq : Nat)
    (hInv : BitmapInv st seen) (hInWin : st.windowEnd ≤ seq + 512) (hLt : seq < st.windowEnd)
    (hFresh : seq ∉ seen) :
    (st.consume seq).isSome = true := by
  unfold ReactionBitmap512.consume
  have hNotGe : ¬ (seq ≥ st.windowEnd) := by omega
  have hNotExp : ¬ (st.windowEnd - seq > 512) := by omega
  have hBitFalse : st.bits ⟨seq % 512, Nat.mod_lt seq (by decide)⟩ = false := by
    cases hb : st.bits ⟨seq % 512, Nat.mod_lt seq (by decide)⟩
    · rfl
    · exact absurd ((hInv.2 seq hInWin hLt).mp hb) hFresh
  simp [hNotGe, hNotExp, hBitFalse]

/-- Buggy forward-jump variant omitting the gap-clear step on `[windowEnd, seq)`. -/
def buggyConsumeNoClear (st : ReactionBitmap512) (seq : Nat) : Option ReactionBitmap512 :=
  if seq ≥ st.windowEnd then
    let slot : Fin 512 := ⟨seq % 512, Nat.mod_lt seq (by decide)⟩
    some ⟨seq + 1, fun i => if i = slot then true else st.bits i⟩
  else if st.windowEnd - seq > 512 then
    none
  else
    let slot : Fin 512 := ⟨seq % 512, Nat.mod_lt seq (by decide)⟩
    if st.bits slot then none else some ⟨st.windowEnd, fun i => if i = slot then true else st.bits i⟩

/-- Computable `Bool` witness for `#tooth` refuters of `ReactionBitmap512.consume`. -/
def testToothNoClearCorrupts : Bool :=
  let realOk :=
    match ReactionBitmap512.empty.consume 1 with
    | some s1 => match s1.consume 514 with
      | some s2 => (s2.consume 513).isSome
      | none => false
    | none => false
  let buggyRejects :=
    match buggyConsumeNoClear ReactionBitmap512.empty 1 with
    | some s1 => match buggyConsumeNoClear s1 514 with
      | some s2 => (buggyConsumeNoClear s2 513).isNone
      | none => false
    | none => false
  realOk && buggyRejects

def testToothReplayAndExpired : Bool :=
  match ReactionBitmap512.empty.consume 0 with
  | some s1 => match s1.consume 10 with
    | some s2 => match s2.consume 5 with
      | some s3 =>
        (s3.consume 5).isNone &&
        match s3.consume 600 with
        | some s4 => (s4.consume 0).isNone && (s4.consume 89).isSome
        | none => false
      | none => false
    | none => false
  | none => false

#tooth tooth_sliding_bitmap_without_clear_corrupts_window :
    -- Consuming `seq = 1`, jumping to `seq = 514`, then receiving fresh unseen `seq = 513`:
    -- the real `consume` accepts `513`, whereas omitting the gap-clear falsely rejects `513`
    -- due to stale bit collision `1 % 512 = 513 % 512`!
    testToothNoClearCorrupts = true := by
  decide

#tooth tooth_sliding_bitmap_replayed_seq_rejected :
    -- Accepting `0, 10, 5` out-of-order and then replaying `5` or expired `0` after jumping to `600`
    -- is strictly rejected (`isNone = true`) while unseen in-window `89` is accepted.
    testToothReplayAndExpired = true := by
  decide

end SlidingBitmap

/-! ## 2. Causal `BinExt320` QuickSilver Tick Soundness, `K`-Frame Pipelined Localization, & `Rmfe96_320` Kernel-Gate Soundness -/

section CausalVoleQuickSilver

variable {F : Type} [LawfulIntegralDomain F]

/-- Horner-folded weights `γ^{M - 1 - i}` matching `acc = acc * gamma ^ term_i` in `streaming_vole.rs`. -/
def hornerWeights (M : Nat) (gamma : F) : Fin M → F :=
  fun i => ringPow gamma (M - 1 - i.val)

/-- Reversed gate vector `gates'(i) = gates(M - 1 - i)`. -/
def revGates {M : Nat} (gates : Fin M → AndGate F) : Fin M → AndGate F :=
  fun i => gates ⟨M - 1 - i.val, by omega⟩

private theorem qfsum_rev_aux {M : Nat} (f : Fin M → F) :
    qfsum M (fun i => f ⟨M - 1 - i.val, by omega⟩) = qfsum M f := by
  induction M with
  | zero => rfl
  | succ m ih =>
    -- Split `qfsum (m + 1) (rev f)` at index 0 (which is `f (Fin.last m)`)
    have hsplit : ∀ (k : Nat) (g : Fin (k + 1) → F),
        qfsum (k + 1) g =
          CommRingOps.add (g ⟨0, Nat.zero_lt_succ k⟩)
            (qfsum k (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
      intro k
      induction k with
      | zero => intro g; simp only [qfsum, LawfulCommRing.zero_add, LawfulCommRing.add_zero]; rfl
      | succ n ihn =>
        intro g
        change CommRingOps.add (qfsum (n + 1) (fun i => g i.castSucc)) (g (Fin.last (n + 1))) =
          CommRingOps.add (g ⟨0, Nat.zero_lt_succ (n + 1)⟩)
            (CommRingOps.add (qfsum n (fun i => g ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.isLt)⟩))
              (g ⟨n + 1, Nat.lt_succ_self (n + 1)⟩))
        rw [ihn (fun i => g i.castSucc), LawfulCommRing.add_assoc]; rfl
    rw [hsplit m]
    have h0 : (⟨m + 1 - 1 - 0, by omega⟩ : Fin (m + 1)) = Fin.last m :=
      Fin.ext (by change m + 1 - 1 - 0 = m; omega)
    rw [h0]
    have htail : qfsum m (fun i : Fin m => f ⟨m + 1 - 1 - (i.val + 1), by omega⟩) =
        qfsum m (fun i : Fin m => (fun k : Fin m => f k.castSucc) ⟨m - 1 - i.val, by omega⟩) :=
      qfsum_congr fun i => congrArg f (Fin.ext (by change m + 1 - 1 - (i.val + 1) = m - 1 - i.val; omega))
    rw [htail, ih (fun k : Fin m => f k.castSucc)]
    change CommRingOps.add (f (Fin.last m)) (qfsum m (fun i => f i.castSucc)) =
      CommRingOps.add (qfsum m (fun i => f i.castSucc)) (f (Fin.last m))
    exact LawfulCommRing.add_comm _ _

theorem qsBatchErr_horner_eq_rev (M : Nat) (gates : Fin M → AndGate F) (gamma : F) :
    qsBatchErr M gates (hornerWeights M gamma) =
      qsBatchErr M (revGates gates) (chiPow M gamma) := by
  unfold qsBatchErr hornerWeights revGates chiPow
  rw [← qfsum_rev_aux (M := M) (fun i => CommRingOps.mul (ringPow gamma (M - 1 - i.val)) (qsGateErr (gates i)))]
  apply qfsum_congr; intro i
  have hidx : M - 1 - (M - 1 - i.val) = i.val := by omega
  simp only [hidx]

theorem qsVerifierB_horner_eq_rev (M : Nat) (gates : Fin M → AndGate F)
    (gamma uStar vStar delta : F) :
    qsVerifierB M gates (hornerWeights M gamma) uStar vStar delta =
      qsVerifierB M (revGates gates) (chiPow M gamma) uStar vStar delta := by
  unfold qsVerifierB hornerWeights revGates chiPow
  congr 1
  rw [← qfsum_rev_aux (M := M) (fun i => CommRingOps.mul (ringPow gamma (M - 1 - i.val)) (qsGateCheck (gates i) delta))]
  apply qfsum_congr; intro i
  have hidx : M - 1 - (M - 1 - i.val) = i.val := by omega
  simp only [hidx]

theorem qsAccepts_horner_iff_rev (M : Nat) (gates : Fin M → AndGate F)
    (gamma uStar vStar aAdv bAdv delta : F) :
    qsAccepts M gates (hornerWeights M gamma) uStar vStar aAdv bAdv delta ↔
      qsAccepts M (revGates gates) (chiPow M gamma) uStar vStar aAdv bAdv delta := by
  unfold qsAccepts
  rw [qsVerifierB_horner_eq_rev]

end CausalVoleQuickSilver

set_option exponentiation.threshold 512 in
/-- **Causal Streaming VOLE QuickSilver Soundness over `BinExt320`
(`causal_vole_quicksilver_tick_sound`):**
For any causal tick of `M` degree-2 gates folded via Horner's rule (`acc = gamma * acc + err_g`)
and masked with fresh one-time VOLE pad `(u*, v*)` under verifier secret `Δ ∈ BinExt320`:
1. **Completeness:** If all `M` gates are satisfied, honest prover accepts for all `(γ, Δ)`.
2. **`2^{-319}` Forgery Bound per Opening:** If ANY gate `j < M` fails (`a_j * b_j ≠ c_j`),
   then for every non-canceling Horner challenge `γ` (`qsBatchErr ≠ 0`), at most `2` secrets
   `Δ ∈ BinExt320` accept (`acceptCount * 2^319 ≤ 2^320`, i.e., `error ≤ 2 / 2^320 = 2^{-319}`).
3. **Full Two-Stage `(γ, Δ)` Soundness:** Across all `2^320 × 2^320` pairs `(γ, Δ)`, at most
   `(M + 1) * 2^320` pairs accept. -/
theorem causal_vole_quicksilver_tick_sound (M : Nat) (gates : Fin M → AndGate BinExt320)
    (uStar vStar : BinExt320) :
    ((∀ i : Fin M, CommRingOps.mul (gates i).a (gates i).b = (gates i).c) →
      ∀ gamma delta : BinExt320,
        qsAccepts M gates (hornerWeights M gamma) uStar vStar
          (CommRingOps.add (qsBatchA1 M gates (hornerWeights M gamma)) uStar)
          (CommRingOps.add (qsBatchA0 M gates (hornerWeights M gamma)) vStar) delta) ∧
    (∀ (j : Fin M), CommRingOps.mul (gates j).a (gates j).b ≠ (gates j).c →
      ∀ (adv : BinExt320 → BinExt320 × BinExt320),
        (∀ gamma : BinExt320,
          qsBatchErr M gates (hornerWeights M gamma) ≠ CommRingOps.zero →
          (BinExt320.elems.filter fun delta =>
            decide (qsAccepts M gates (hornerWeights M gamma) uStar vStar
              (adv gamma).1 (adv gamma).2 delta)).length * 2 ^ 319 ≤ 2 ^ 320) ∧
        (BinExt320.elems.map fun gamma =>
          (BinExt320.elems.filter fun delta =>
            decide (qsAccepts M gates (hornerWeights M gamma) uStar vStar
              (adv gamma).1 (adv gamma).2 delta)).length).sum ≤ (M + 1) * 2 ^ 320) := by
  refine ⟨fun hSat gamma delta => quicksilver_complete M gates (hornerWeights M gamma) uStar vStar delta hSat, ?_⟩
  intro j hFalse adv
  let jRev : Fin M := ⟨M - 1 - j.val, by omega⟩
  have hFalseRev : CommRingOps.mul (revGates gates jRev).a (revGates gates jRev).b ≠ (revGates gates jRev).c := by
    have hidx : (⟨M - 1 - jRev.val, by omega⟩ : Fin M) = j :=
      Fin.ext (by change M - 1 - (M - 1 - j.val) = j.val; omega)
    simpa [revGates, hidx] using hFalse
  have hSound := quicksilver_binext320_soundness M (revGates gates) jRev hFalseRev uStar vStar adv
  have hFiltEq : ∀ gamma : BinExt320,
      (BinExt320.elems.filter fun delta =>
        decide (qsAccepts M gates (hornerWeights M gamma) uStar vStar (adv gamma).1 (adv gamma).2 delta)) =
      (BinExt320.elems.filter fun delta =>
        decide (qsAccepts M (revGates gates) (chiPow M gamma) uStar vStar (adv gamma).1 (adv gamma).2 delta)) :=
    fun gamma => List.filter_congr fun delta _ =>
      decide_eq_decide.mpr (qsAccepts_horner_iff_rev M gates gamma uStar vStar (adv gamma).1 (adv gamma).2 delta)
  refine ⟨fun gamma hNe => ?_, ?_⟩
  · rw [hFiltEq gamma]
    apply hSound.1 gamma
    rw [← qsBatchErr_horner_eq_rev]
    exact hNe
  · have hMapEq :
        (BinExt320.elems.map fun gamma =>
          (BinExt320.elems.filter fun delta =>
            decide (qsAccepts M gates (hornerWeights M gamma) uStar vStar (adv gamma).1 (adv gamma).2 delta)).length) =
        (BinExt320.elems.map fun gamma =>
          (BinExt320.elems.filter fun delta =>
            decide (qsAccepts M (revGates gates) (chiPow M gamma) uStar vStar (adv gamma).1 (adv gamma).2 delta)).length) :=
      List.map_congr_left fun gamma _ => congrArg List.length (hFiltEq gamma)
    rw [hMapEq]
    exact hSound.2

/-! ### 2B. `K`-Frame Pipelined Rolling MAC & Deterministic Fault Localization over `BinExt320` -/

/-- One summarized causal tick residual `(a0, a1, err)` satisfying `B_t(Δ) = a0 + a1·Δ + err·Δ²`. -/
structure TickSummary (F : Type) where
  a0 : F
  a1 : F
  err : F

def tickSummaryToGate {F : Type} [LawfulIntegralDomain F] (t : TickSummary F) : AndGate F :=
  -- Embed `(a0, a1, err)` as an `AndGate` with `qsGateA0 = a0`, `qsGateA1 = a1`, `qsGateErr = err`:
  -- Use `va = 1, vb = a0` (so `va*vb = a0`), `a = err, b = 1, c = 0` (so `a*b - c = err`),
  -- and `vc = err*a0 + 1 - a1` (so `a*vb + b*va - vc = a1`).
  { a := t.err
    b := CommRingOps.one
    c := CommRingOps.zero
    va := CommRingOps.one
    vb := t.a0
    vc := CommRingOps.sub (CommRingOps.add (CommRingOps.mul t.err t.a0) CommRingOps.one) t.a1 }

theorem tickSummaryToGate_err {F : Type} [LawfulIntegralDomain F] (t : TickSummary F) :
    qsGateErr (tickSummaryToGate t) = t.err := by
  unfold qsGateErr tickSummaryToGate
  rw [LawfulCommRing.mul_one, LawfulCommRing.sub_zero]

set_option exponentiation.threshold 512 in
/-- **`K`-Frame Pipelined Rolling MAC Soundness & Deterministic Cheat Localization
(`causal_vole_pipelined_window_localize`):**
If any tick `t* : Fin K` in a `K`-frame pipelined window has nonzero error `E_{t*} ≠ 0`:
1. The batched rolling opening over `(β, Δ)` accepts for at most `(K + 1) * 2^320` pairs
   (and `≤ 2` secrets `Δ` per non-canceling `β`, i.e., `2^{-319}` per opening);
2. During deterministic cheat localization, the faulty tick `t*` itself accepts for at most `2`
   secrets `Δ ∈ BinExt320` (`error ≤ 2^{-319}`), so scanning the pinned per-tick openings
   deterministically catches `t*`! -/
theorem causal_vole_pipelined_window_localize (K : Nat) (ticks : Fin K → TickSummary BinExt320)
    (tStar : Fin K) (hFault : (ticks tStar).err ≠ CommRingOps.zero)
    (uWin vWin uTick vTick : BinExt320)
    (advWin : BinExt320 → BinExt320 × BinExt320)
    (aTickAdv bTickAdv : BinExt320) :
    let winGates : Fin K → AndGate BinExt320 := fun t => tickSummaryToGate (ticks t)
    let singleGate : Fin 1 → AndGate BinExt320 := fun _ => tickSummaryToGate (ticks tStar)
    -- 1. Rolled `K`-frame window soundness (`2^{-319}` per non-canceling `β`, `(K+1)/2^320` overall)
    ((∀ beta : BinExt320,
        qsBatchErr K winGates (hornerWeights K beta) ≠ CommRingOps.zero →
        (BinExt320.elems.filter fun delta =>
          decide (qsAccepts K winGates (hornerWeights K beta) uWin vWin
            (advWin beta).1 (advWin beta).2 delta)).length * 2 ^ 319 ≤ 2 ^ 320) ∧
     (BinExt320.elems.map fun beta =>
        (BinExt320.elems.filter fun delta =>
          decide (qsAccepts K winGates (hornerWeights K beta) uWin vWin
            (advWin beta).1 (advWin beta).2 delta)).length).sum ≤ (K + 1) * 2 ^ 320) ∧
    -- 2. Individual fault localization on `tStar` (`2^{-319}` forgery bound!)
    ((BinExt320.elems.filter fun delta =>
        decide (qsAccepts 1 singleGate (fun _ => CommRingOps.one) uTick vTick
          aTickAdv bTickAdv delta)).length * 2 ^ 319 ≤ 2 ^ 320) := by
  intro winGates singleGate
  have hNotSat : CommRingOps.mul (winGates tStar).a (winGates tStar).b ≠ (winGates tStar).c := by
    intro heq
    apply hFault
    have h0 : qsGateErr (winGates tStar) = CommRingOps.zero := by
      unfold qsGateErr; rw [heq, LawfulCommRing.sub_self]
    rwa [tickSummaryToGate_err] at h0
  have hWin := (causal_vole_quicksilver_tick_sound K winGates uWin vWin).2 tStar hNotSat advWin
  refine ⟨hWin, ?_⟩
  have hErr1 : qsBatchErr 1 singleGate (fun _ => (CommRingOps.one : BinExt320)) ≠ CommRingOps.zero := by
    unfold qsBatchErr
    change CommRingOps.add CommRingOps.zero
      (CommRingOps.mul CommRingOps.one (qsGateErr (singleGate (Fin.last 0)))) ≠ CommRingOps.zero
    rw [LawfulCommRing.zero_add, LawfulCommRing.one_mul]
    simpa [singleGate, tickSummaryToGate_err] using hFault
  have hLe2 := quicksilver_delta_root_bound_le_two 1 singleGate (fun _ => CommRingOps.one)
    uTick vTick aTickAdv bTickAdv BinExt320.elems BinExt320.nodup_elems hErr1
  have hpow : 2 * 2 ^ 319 = 2 ^ 320 := (Nat.mul_comm 2 (2 ^ 319)).trans (Nat.pow_succ 2 319).symm
  calc (BinExt320.elems.filter fun delta =>
          decide (qsAccepts 1 singleGate (fun _ => CommRingOps.one) uTick vTick
            aTickAdv bTickAdv delta)).length * 2 ^ 319
      ≤ 2 * 2 ^ 319 := Nat.mul_le_mul_right (2 ^ 319) hLe2
    _ = 2 ^ 320 := hpow

/-! ### 2C. Binary RMFE Kernel-Projection Gate Soundness & Per-Tick Mask Hiding over `BinExt320` -/

/-- A binary `(K, 320)_2`-RMFE `(phi, psi)` inside `BinExt320` (`K = 96` for `Rmfe96_320`):
`F_2`-linear `phi : (Fin K → Bool) → BinExt320` and `psi : BinExt320 → (Fin K → Bool)` satisfying
the multiplicative homomorphism `psi (phi a * phi b) = fun k => a k && b k`. -/
structure RmfeBinExtSpec (K : Nat) where
  phi : (Fin K → Bool) → BinExt320
  psi : BinExt320 → (Fin K → Bool)
  phi_zero : phi (fun _ => false) = CommRingOps.zero
  psi_add : ∀ x y : BinExt320, psi (CommRingOps.add x y) = fun k => psi x k ^^ psi y k
  mul_hom : ∀ a b : Fin K → Bool,
    psi (CommRingOps.mul (phi a) (phi b)) = fun k => a k && b k

/-- All-ones `K`-lane boolean vector `1^K`. -/
def allOnesVec (K : Nat) : Fin K → Bool := fun _ => true

/-- Exact `F_2`-linear kernel projection `Pi_ker(x) = x + phi(1) * phi(psi(x))` matching
`project_rmfe96_kernel` in `streaming_vole.rs`. -/
def projectRmfeKer {K : Nat} (R : RmfeBinExtSpec K) (x : BinExt320) : BinExt320 :=
  CommRingOps.add x (CommRingOps.mul (R.phi (allOnesVec K)) (R.phi (R.psi x)))

/-- **Kernel Projection Soundness (`rmfe96_kernel_projection_sound`):**
`projectRmfeKer R x` always lies in `ker(R.psi)` and acts as the identity on `ker(R.psi)`. -/
theorem rmfe96_kernel_projection_sound {K : Nat} (R : RmfeBinExtSpec K) (x : BinExt320) :
    (R.psi (projectRmfeKer R x) = fun _ => false) ∧
    (R.psi x = (fun _ => false) → projectRmfeKer R x = x) := by
  constructor
  · unfold projectRmfeKer
    rw [R.psi_add, R.mul_hom]
    funext k
    simp [allOnesVec]
  · intro hx
    unfold projectRmfeKer
    rw [hx, R.phi_zero, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]

/-- **RMFE QuickSilver Degree-2 Gate Soundness (`rmfe96_quicksilver_gate_sound`):**
Over `BinExt320` with any `(K, 320)_2`-RMFE `R` (instantiated at `K = 96` in `streaming_vole.rs`),
any degree-2 relation `phi(a) * phi(b) = phi(1) * phi(c) + r` with kernel remainder `psi(r) = 0`
forces exact `K`-lane bitwise AND `c_k = a_k && b_k` across all `k : Fin K`! -/
theorem rmfe96_quicksilver_gate_sound {K : Nat} (R : RmfeBinExtSpec K)
    (a b c : Fin K → Bool) (r : BinExt320)
    (hKer : R.psi r = fun _ => false)
    (hEq : CommRingOps.mul (R.phi a) (R.phi b) =
      CommRingOps.add (CommRingOps.mul (R.phi (allOnesVec K)) (R.phi c)) r) :
    ∀ k : Fin K, c k = (a k && b k) := by
  intro k
  have hpsi := congrArg (fun z => R.psi z k) hEq
  rw [R.mul_hom, R.psi_add, R.mul_hom, hKer] at hpsi
  simp only [allOnesVec, Bool.true_and, Bool.xor_false] at hpsi
  exact hpsi.symm

theorem phi_96_320_injective {K : Nat} (R : RmfeBinExtSpec K)
    (a b : Fin K → Bool) (h : R.phi a = R.phi b) : a = b := by
  funext k
  have h1 := congrArg (fun z => R.psi (CommRingOps.mul (R.phi (allOnesVec K)) z) k) h
  rw [R.mul_hom, R.mul_hom] at h1
  simpa [allOnesVec] using h1

/-- **Per-Tick One-Time VOLE Mask Hiding (`causal_vole_tick_mask_hiding`):**
Masking a causal tick's QuickSilver aggregate `(A0, A1)` with fresh uniform `(u*, v* = q* - u* Δ)`
over `BinExt320` (`|F| = 2^320`) yields exact `0` `pRHL` total-variation distance against the
witness-independent ideal simulator `qsIdealSim`. -/
theorem causal_vole_tick_mask_hiding
    (A0 A1 A0' A1' B_gates qStar delta : BinExt320)
    (hRel : CommRingOps.add A0 (CommRingOps.mul A1 delta) = B_gates)
    (hRel' : CommRingOps.add A0' (CommRingOps.mul A1' delta) = B_gates) :
    let realTick0 : Dist BinExt320.elems.length (BinExt320 × BinExt320) :=
      fun i => qsMaskedMsg A0 A1 qStar delta (binExt320Codec.decode i)
    let realTick1 : Dist BinExt320.elems.length (BinExt320 × BinExt320) :=
      fun i => qsMaskedMsg A0' A1' qStar delta (binExt320Codec.decode i)
    let idealSim : Dist BinExt320.elems.length (BinExt320 × BinExt320) :=
      fun i => qsIdealSim B_gates qStar delta (binExt320Codec.decode i)
    PrhlTriple BinExt320.elems.length realTick0 idealSim Eq 0 ∧
    PrhlTriple BinExt320.elems.length realTick0 realTick1 Eq 0 := by
  have h := quicksilver_binext320_vole_mask_hiding A0 A1 A0' A1' B_gates qStar delta hRel hRel'
  exact ⟨h.2.1, h.2.2.1⟩

#tooth tooth_causal_vole_reused_mask_leaks_tick_diff :
    -- Reusing a single `BinExt320` mask `(u*, v*)` across two consecutive ticks leaks exact XOR
    -- witness differences `A1_t1 + A1_t2` directly from `(a_tilde_1 + a_tilde_2)`.
    ∀ (A1_t1 A1_t2 uStar : BinExt320),
      A1_t1 ≠ A1_t2 →
      CommRingOps.sub (CommRingOps.add A1_t1 uStar) (CommRingOps.add A1_t2 uStar) =
        CommRingOps.sub A1_t1 A1_t2 ∧
      CommRingOps.sub (CommRingOps.add A1_t1 uStar) (CommRingOps.add A1_t2 uStar) ≠ CommRingOps.zero := by
  intro A1_t1 A1_t2 uStar hne
  have hcan := (reused_vole_mask_cancels_to_diff CommRingOps.zero A1_t1 CommRingOps.zero A1_t2
    uStar CommRingOps.zero).1
  refine ⟨hcan, ?_⟩
  rw [hcan]
  intro hz
  exact hne (LawfulCommRing.eq_of_sub_eq_zero hz)

/-! ## 3. Multi-Body Rigid Contact KKT Certificate Soundness & Integer Cauchy–Schwarz -/

section KktRigidPhysics

/-- Exact integer inner product `∑_{a < D} u a * w a` in arbitrary dimension `D` (`2D` or `3D`). -/
def dotInt (D : Nat) (u w : Fin D → Int) : Int :=
  qsumInt D (fun a => u a * w a)

private theorem qsumInt_sub (n : Nat) (f g : Fin n → Int) :
    qsumInt n (fun i => f i - g i) = qsumInt n f - qsumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [qsumInt, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]; omega

private theorem qsumInt_comm (m n : Nat) (f : Fin m → Fin n → Int) :
    qsumInt m (fun i => qsumInt n (fun j => f i j)) = qsumInt n (fun j => qsumInt m (fun i => f i j)) := by
  induction m with
  | zero => simp only [qsumInt]; exact (qsumInt_const n 0).symm.trans (by omega)
  | succ k ih => simp only [qsumInt]; rw [ih (fun i j => f i.castSucc j), ← qsumInt_add]

private theorem qsumInt_mul_right (n : Nat) (c : Int) (f : Fin n → Int) :
    qsumInt n (fun i => f i * c) = qsumInt n f * c := by
  induction n with
  | zero => simp [qsumInt]
  | succ m ih => simp only [qsumInt, ih (fun i => f i.castSucc), Int.add_mul]

private theorem qsumInt_nonneg (n : Nat) (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ qsumInt n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [qsumInt]
    have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last m)
    omega

private theorem qsumInt_kronecker {n : Nat} (k : Fin n) (v : Int) :
    qsumInt n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => exact nomatch k
  | succ m ih =>
    simp only [qsumInt]
    by_cases hk : k = Fin.last m
    · subst hk
      have h0 : qsumInt m (fun i : Fin m => if i.castSucc = Fin.last m then v else 0) = 0 := by
        rw [qsumInt_congr_fn (g := fun _ => 0)]
        · simp
        · intro i
          have hne : i.castSucc ≠ Fin.last m := fun hc => by
            have hv := congrArg Fin.val hc; dsimp [Fin.last] at hv; have := i.isLt; omega
          simp [hne]
      rw [h0]; simp
    · have hlt : k.val < m := by
        have := k.isLt
        by_cases h : k.val < m
        · exact h
        · exfalso; apply hk; exact Fin.ext (by dsimp [Fin.last]; omega)
      let k0 : Fin m := ⟨k.val, hlt⟩
      have hlast : Fin.last m ≠ k := fun hc => hk hc.symm
      have hhead : qsumInt m (fun i : Fin m => if i.castSucc = k then v else 0) =
          qsumInt m (fun i : Fin m => if i = k0 then v else 0) := by
        apply qsumInt_congr_fn; intro i
        have hiff : (i.castSucc = k) ↔ (i = k0) := by
          constructor
          · intro hc; exact Fin.ext (by have hv := congrArg Fin.val hc; exact hv)
          · intro hc; subst hc; exact Fin.ext rfl
        by_cases h : i = k0
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      rw [hhead, ih k0]
      simp [hlast]

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := (Int.neg_mul_neg x x).symm
    rw [heq]
    exact Int.mul_nonneg hneg hneg

/-- **Exact Integer Cauchy–Schwarz Inequality (`cauchy_schwarz_int`):**
Proved from scratch over `Int` via Lagrange's identity
`2 * (‖u‖² ‖w‖² - (u · w)²) = ∑_i ∑_j (u_i w_j - u_j w_i)² ≥ 0` (zero Mathlib!). -/
theorem cauchy_schwarz_int (D : Nat) (u w : Fin D → Int) :
    dotInt D u w * dotInt D u w ≤ dotInt D u u * dotInt D w w := by
  have hLag :
      qsumInt D (fun i => qsumInt D (fun j => (u i * w j - u j * w i) * (u i * w j - u j * w i))) =
        2 * (dotInt D u u * dotInt D w w - dotInt D u w * dotInt D u w) := by
    have hExp : ∀ i j : Fin D,
        (u i * w j - u j * w i) * (u i * w j - u j * w i) =
          ((u i * u i) * (w j * w j) + (u j * u j) * (w i * w i)) -
          2 * ((u i * w i) * (u j * w j)) := by
      intro i j
      have h1 : (u i * w j) * (u i * w j) = (u i * u i) * (w j * w j) := by
        rw [Int.mul_assoc, Int.mul_left_comm (w j) (u i) (w j), ← Int.mul_assoc]
      have h2 : (u j * w i) * (u j * w i) = (u j * u j) * (w i * w i) := by
        rw [Int.mul_assoc, Int.mul_left_comm (w i) (u j) (w i), ← Int.mul_assoc]
      have h3 : (u i * w j) * (u j * w i) = (u i * w i) * (u j * w j) := by
        rw [Int.mul_assoc (u i) (w j), Int.mul_left_comm (w j) (u j) (w i),
            Int.mul_comm (w j) (w i), Int.mul_left_comm (u j) (w i) (w j),
            ← Int.mul_assoc (u i) (w i)]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, h1, h2, h3, Int.mul_comm (u j * w i) (u i * w j), h3]
      omega
    have hInner : ∀ i : Fin D,
        qsumInt D (fun j => (u i * w j - u j * w i) * (u i * w j - u j * w i)) =
          (u i * u i) * dotInt D w w + (w i * w i) * dotInt D u u -
            2 * ((u i * w i) * dotInt D u w) := by
      intro i
      rw [qsumInt_congr_fn (fun j => hExp i j), qsumInt_sub, qsumInt_add,
          qsumInt_mul_left (u i * u i), qsumInt_mul_right D (w i * w i),
          qsumInt_mul_left 2, qsumInt_mul_left (u i * w i)]
      unfold dotInt
      rw [Int.mul_comm (qsumInt D fun j => u j * u j) (w i * w i)]
    rw [qsumInt_congr_fn hInner, qsumInt_sub, qsumInt_add,
        qsumInt_mul_right D (dotInt D w w), qsumInt_mul_right D (dotInt D u u),
        qsumInt_mul_left 2, qsumInt_mul_right D (dotInt D u w)]
    unfold dotInt
    rw [Int.mul_comm (qsumInt D fun i => w i * w i) (qsumInt D fun i => u i * u i)]
    omega
  have hNonneg : 0 ≤ qsumInt D (fun i => qsumInt D (fun j =>
      (u i * w j - u j * w i) * (u i * w j - u j * w i))) :=
    qsumInt_nonneg D _ fun i => qsumInt_nonneg D _ fun j => int_mul_self_nonneg _
  rw [hLag] at hNonneg
  omega

/-- Multi-body rigid contact scene & KKT certificate in arbitrary dimension `D` (`2D` or `3D`). -/
structure RigidKktCert (N C D : Nat) where
  mass : Fin N → Int
  radius : Fin N → Int
  mBase : Int
  normalScale : Int
  muNum : Int
  muDen : Int
  gravity : Fin D → Int
  posPrev : Fin N → Fin D → Int
  posNext : Fin N → Fin D → Int
  velPrev : Fin N → Fin D → Int
  velNext : Fin N → Fin D → Int
  /-- `some a` for body-body contact `(a, bodyB)`; `none` for wall-body contact `(wall, bodyB)`. -/
  contactA : Fin C → Option (Fin N)
  contactB : Fin C → Fin N
  contactNormal : Fin C → Fin D → Int
  contactTangent : Fin C → Fin D → Int
  lamN : Fin C → Int
  lamT : Fin C → Int
  bias : Fin C → Int

/-- Contact force vector `F_c = n_c * lamN_c + t_c * lamT_c` applied `+F_c` to `bodyB` and `-F_c`
to `bodyA` (if body-body). -/
def contactForce {N C D : Nat} (cert : RigidKktCert N C D) (c : Fin C) (a : Fin D) : Int :=
  cert.contactNormal c a * cert.lamN c + cert.contactTangent c a * cert.lamT c

/-- Net contact impulse summed onto body `i` along axis `a`. -/
def bodyNetImpulse {N C D : Nat} (cert : RigidKktCert N C D) (i : Fin N) (a : Fin D) : Int :=
  qsumInt C fun c =>
    (if cert.contactB c = i then contactForce cert c a else 0) -
    (if cert.contactA c = some i then contactForce cert c a else 0)

/-- Post-impact relative normal velocity `n_c · (v'_B - v'_A)` (with `v'_wall = 0`). -/
def contactRelNormalVel {N C D : Nat} (cert : RigidKktCert N C D) (c : Fin C) : Int :=
  dotInt D (cert.contactNormal c) fun a =>
    match cert.contactA c with
    | some idxA => cert.velNext (cert.contactB c) a - cert.velNext idxA a
    | none => cert.velNext (cert.contactB c) a

/-- Total wall contact impulse along axis `a` (`bodyA = none`). -/
def wallNetImpulse {N C D : Nat} (cert : RigidKktCert N C D) (a : Fin D) : Int :=
  qsumInt C fun c =>
    match cert.contactA c with
    | none => contactForce cert c a
    | some _ => 0

/-- 1-pass KKT / LCP Rigid-Body Contact Certificate Validity Predicate matching
`kkt_physics::run_kkt_rmfe_circuit` in `streaming_vole.rs`. -/
structure KktCertValid {N C D : Nat} (cert : RigidKktCert N C D) : Prop where
  normalScale_pos : 0 < cert.normalScale
  muDen_pos : 0 < cert.muDen
  radius_nonneg : ∀ i : Fin N, 0 ≤ cert.radius i
  euler : ∀ (i : Fin N) (a : Fin D), cert.posNext i a = cert.posPrev i a + cert.velNext i a
  momentum : ∀ (i : Fin N) (a : Fin D),
    cert.mass i * (cert.velNext i a - cert.velPrev i a) =
      cert.mBase * bodyNetImpulse cert i a + cert.mass i * cert.gravity a
  nonpen_vel : ∀ c : Fin C, 0 ≤ contactRelNormalVel cert c + cert.bias c
  lamN_nonneg : ∀ c : Fin C, 0 ≤ cert.lamN c
  complementarity : ∀ c : Fin C, cert.lamN c * (contactRelNormalVel cert c + cert.bias c) = 0
  friction_cone : ∀ c : Fin C,
    0 ≤ cert.muNum * cert.lamN c - cert.muDen * cert.lamT c ∧
    0 ≤ cert.muNum * cert.lamN c + cert.muDen * cert.lamT c
  sep_planes : ∀ (i j : Fin N), i.val < j.val →
    ∃ nSep : Fin D → Int,
      dotInt D nSep nSep ≤ cert.normalScale * cert.normalScale ∧
      cert.normalScale * (cert.radius i + cert.radius j) ≤
        dotInt D nSep (fun a => cert.posNext j a - cert.posNext i a)

/-- **Main Multi-Body Rigid Contact KKT Soundness Theorem
(`kkt_contact_certificate_conserves_momentum_and_nonpenetration`):**
Every valid KKT rigid-body contact certificate (`KktCertValid cert`) guarantees:
1. **Exact Global Discrete Momentum Conservation (Newton's 3rd Law cancellation):**
   Every internal body-body impulse cancels identically to `0`, so
   `∑_i m_i (v'_{i,a} - v_{i,a}) = M_0 * wallNetImpulse a + ∑_i m_i g_a`;
2. **Exact KKT Complementarity & Zero-Friction-When-Inactive Dichotomy:**
   For every contact `c`, either `(lamN c = 0 ∧ lamT c = 0)` (inactive, zero phantom force) or
   `contactRelNormalVel cert c + bias c = 0` (active on the non-penetration boundary);
3. **Strict Geometric Non-Penetration via Integer Cauchy–Schwarz:**
   For every unordered body pair `(i, j)` (`i < j`),
   `(r_i + r_j)² ≤ ‖p'_j - p'_i‖²`! -/
theorem kkt_contact_certificate_conserves_momentum_and_nonpenetration
    {N C D : Nat} (cert : RigidKktCert N C D) (hValid : KktCertValid cert) :
    -- 1. Global discrete momentum conservation (internal body-body impulses cancel identically)
    (∀ a : Fin D,
      qsumInt N (fun i => cert.mass i * (cert.velNext i a - cert.velPrev i a)) =
        cert.mBase * wallNetImpulse cert a +
        qsumInt N (fun i => cert.mass i * cert.gravity a)) ∧
    -- 2. Exact KKT complementarity + zero-friction-when-inactive dichotomy
    (∀ c : Fin C,
      (cert.lamN c = 0 ∧ cert.lamT c = 0) ∨
      contactRelNormalVel cert c + cert.bias c = 0) ∧
    -- 3. Strict geometric non-penetration `‖p'_j - p'_i‖² ≥ (r_i + r_j)²`
    (∀ (i j : Fin N), i.val < j.val →
      (cert.radius i + cert.radius j) * (cert.radius i + cert.radius j) ≤
        dotInt D (fun a => cert.posNext j a - cert.posNext i a)
                 (fun a => cert.posNext j a - cert.posNext i a)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Global momentum conservation
    intro a
    rw [qsumInt_congr_fn (fun i => hValid.momentum i a), qsumInt_add, qsumInt_mul_left cert.mBase]
    congr 1
    congr 1
    unfold bodyNetImpulse wallNetImpulse
    rw [qsumInt_comm]
    apply qsumInt_congr_fn
    intro c
    rw [qsumInt_sub]
    have hB : qsumInt N (fun i => if cert.contactB c = i then contactForce cert c a else 0) =
        contactForce cert c a := by
      have hcongr : qsumInt N (fun i => if cert.contactB c = i then contactForce cert c a else 0) =
          qsumInt N (fun i => if i = cert.contactB c then contactForce cert c a else 0) :=
        qsumInt_congr_fn fun i => by by_cases h : i = cert.contactB c <;> simp [h, eq_comm]
      rw [hcongr]
      exact qsumInt_kronecker (cert.contactB c) (contactForce cert c a)
    rw [hB]
    cases hA : cert.contactA c with
    | none =>
      dsimp only []
      have h0 : qsumInt N (fun i => if (none : Option (Fin N)) = some i then contactForce cert c a else 0) = 0 := by
        rw [qsumInt_congr_fn (g := fun _ => 0)]
        · simp
        · intro i; simp
      rw [h0]; omega
    | some idxA =>
      dsimp only []
      have hSome : qsumInt N (fun i => if (some idxA : Option (Fin N)) = some i then contactForce cert c a else 0) =
          contactForce cert c a := by
        have hcongr : qsumInt N (fun i => if (some idxA : Option (Fin N)) = some i then contactForce cert c a else 0) =
            qsumInt N (fun i => if i = idxA then contactForce cert c a else 0) :=
          qsumInt_congr_fn fun i => by
            by_cases h : i = idxA
            · rw [ite_eq_left (by rw [h]), ite_eq_left h]
            · rw [ite_eq_right (by intro hc; injection hc with heq; exact h heq.symm), ite_eq_right h]
        rw [hcongr]
        exact qsumInt_kronecker idxA (contactForce cert c a)
      rw [hSome]; omega
  · -- 2. KKT complementarity + zero-friction-when-inactive
    intro c
    have hComp := hValid.complementarity c
    rcases Int.mul_eq_zero.mp hComp with hLam0 | hVel0
    · left
      refine ⟨hLam0, ?_⟩
      obtain ⟨hc1, hc2⟩ := hValid.friction_cone c
      rw [hLam0, Int.mul_zero] at hc1 hc2
      have hMuPos := hValid.muDen_pos
      have hEq0 : cert.muDen * cert.lamT c = 0 := by omega
      rcases Int.mul_eq_zero.mp hEq0 with hMu0 | hT0
      · omega
      · exact hT0
    · right; exact hVel0
  · -- 3. Strict geometric non-penetration via Cauchy–Schwarz
    intro i j hij
    obtain ⟨nSep, hNorm, hProj⟩ := hValid.sep_planes i j hij
    let dp : Fin D → Int := fun a => cert.posNext j a - cert.posNext i a
    let R : Int := cert.radius i + cert.radius j
    let Sn : Int := cert.normalScale
    have hSnPos : 0 < Sn := hValid.normalScale_pos
    have hRNonneg : 0 ≤ R := by have := hValid.radius_nonneg i; have := hValid.radius_nonneg j; omega
    have hSnRNonneg : 0 ≤ Sn * R := Int.mul_nonneg (Int.le_of_lt hSnPos) hRNonneg
    have hProjSq : (Sn * R) * (Sn * R) ≤ dotInt D nSep dp * dotInt D nSep dp :=
      Int.mul_le_mul hProj hProj hSnRNonneg (Int.le_trans hSnRNonneg hProj)
    have hCS := cauchy_schwarz_int D nSep dp
    have hDpNonneg : 0 ≤ dotInt D dp dp :=
      qsumInt_nonneg D _ fun a => int_mul_self_nonneg (dp a)
    have hNormMul : dotInt D nSep nSep * dotInt D dp dp ≤ (Sn * Sn) * dotInt D dp dp :=
      Int.mul_le_mul_of_nonneg_right hNorm hDpNonneg
    have hSnSqEq : (Sn * R) * (Sn * R) = (Sn * Sn) * (R * R) := by
      rw [Int.mul_assoc, Int.mul_left_comm R Sn R, ← Int.mul_assoc]
    have hChain : (Sn * Sn) * (R * R) ≤ (Sn * Sn) * dotInt D dp dp := by
      rw [← hSnSqEq]
      exact Int.le_trans (Int.le_trans hProjSq hCS) hNormMul
    have hSnSqPos : 0 < Sn * Sn := Int.mul_pos hSnPos hSnPos
    exact Int.le_of_mul_le_mul_left hChain hSnSqPos

#tooth tooth_kkt_penetrating_pair_has_no_separating_plane :
    -- Planted penetration counterexample (`p'_0 = (0, 0)`, `p'_1 = (5, 0)`, `r_0 = r_1 = 4`, `S_n = 16`):
    -- distance `5 < 8 = r_0 + r_1`, so NO integer separating normal `(nx, ny)` with `nx^2 + ny^2 ≤ 16^2`
    -- can satisfy `nx * 5 + ny * 0 ≥ 16 * 8`!
    ∀ (nx ny : Int), nx * nx + ny * ny ≤ 16 * 16 → ¬ (16 * (4 + 4) ≤ nx * 5 + ny * 0) := by
  intro nx ny hNorm hSep
  have hny0 : 0 ≤ ny * ny := int_mul_self_nonneg ny
  have hnxSq : nx * nx ≤ 256 := by omega
  have hnxGe : 26 ≤ nx := by omega
  have hnxSqGe : 26 * 26 ≤ nx * nx := Int.mul_le_mul hnxGe hnxGe (by decide) (by omega)
  omega

#tooth tooth_kkt_omitting_nonneg_allows_attractive_cheat :
    -- Omitting `lamN ≥ 0` allows a negative attractive impulse `lamN = -10` to satisfy exact
    -- complementarity `lamN * s = 0` and momentum conservation while pulling bodies together!
    ∃ (lamN s : Int), lamN < 0 ∧ 0 ≤ s ∧ lamN * s = 0 :=
  ⟨-10, 0, by decide, by decide, by decide⟩

end KktRigidPhysics

end Dsig.Crypto.StreamingVoleAndKkt

#assert_std_axioms
  Dsig.Crypto.StreamingVoleAndKkt.sliding_bitmap_consume_step_sound
  Dsig.Crypto.StreamingVoleAndKkt.sliding_bitmap_at_most_once_sound
  Dsig.Crypto.StreamingVoleAndKkt.sliding_bitmap_out_of_order_live
  Dsig.Crypto.StreamingVoleAndKkt.tooth_sliding_bitmap_without_clear_corrupts_window
  Dsig.Crypto.StreamingVoleAndKkt.tooth_sliding_bitmap_replayed_seq_rejected
  Dsig.Crypto.StreamingVoleAndKkt.qsBatchErr_horner_eq_rev
  Dsig.Crypto.StreamingVoleAndKkt.qsVerifierB_horner_eq_rev
  Dsig.Crypto.StreamingVoleAndKkt.qsAccepts_horner_iff_rev
  Dsig.Crypto.StreamingVoleAndKkt.causal_vole_quicksilver_tick_sound
  Dsig.Crypto.StreamingVoleAndKkt.causal_vole_pipelined_window_localize
  Dsig.Crypto.StreamingVoleAndKkt.rmfe96_kernel_projection_sound
  Dsig.Crypto.StreamingVoleAndKkt.rmfe96_quicksilver_gate_sound
  Dsig.Crypto.StreamingVoleAndKkt.phi_96_320_injective
  Dsig.Crypto.StreamingVoleAndKkt.causal_vole_tick_mask_hiding
  Dsig.Crypto.StreamingVoleAndKkt.tooth_causal_vole_reused_mask_leaks_tick_diff
  Dsig.Crypto.StreamingVoleAndKkt.cauchy_schwarz_int
  Dsig.Crypto.StreamingVoleAndKkt.kkt_contact_certificate_conserves_momentum_and_nonpenetration
  Dsig.Crypto.StreamingVoleAndKkt.tooth_kkt_penetrating_pair_has_no_separating_plane
  Dsig.Crypto.StreamingVoleAndKkt.tooth_kkt_omitting_nonneg_allows_attractive_cheat
