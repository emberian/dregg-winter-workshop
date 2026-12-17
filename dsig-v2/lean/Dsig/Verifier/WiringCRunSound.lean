import Dsig.Verifier.WiringCRun
import Dsig.Verifier.WiringCover

/-! # The compiled wiring receiver is sound

`Dsig.Verifier.WiringC.receive` is what `dsig-slab` runs for the wiring after its header
(`wiring_lean::receive`, called by `Wiring::verify_bound`). `receive_sound` bounds, over the
challenges it draws, how often it accepts and returns claims that are all true of a table on
which the wiring fails: at most `(μ + 2 v_max) |S|^(μ + Σ v_B) / |S|` of the tuples. It is a
theorem about the definition that runs, at the model of `Dsig.Verifier.WiringCDyn`, with no
hypothesis on the drawn `r`.

* `count_mid`: a stage in the middle of a challenge tuple, counted over every prefix.
* `mle_block`: for an aligned block, the extension at `ρ ‖ bits(off / 2^v)` is the block's own
  table's extension at `ρ` (what the receiver's returned point `fullB` means).
* `withCh`, `recvOk_ch`, `rOf_ch`, `share_ch`, `rhoB_ch`, `Qb_ch`: the receiver's reading of a
  challenge tuple `r ‖ ρ_1 ‖ … ‖ ρ_nB`.
* `receive_sound`: the composition (its docstring gives the derivation and every hypothesis's
  discharger).
-/

namespace Dsig.Verifier.WiringCRunSound

open Dsig.Verifier.WiringC hiding zero one bit eqBit
open Dsig.Verifier.WiringCDyn
open Dsig.Verifier.WiringCRun
open Dsig.Verifier.WiringCWords (WordsOk decode)
open Dsig.Verifier.WiringSpec (Wiring)
open Dsig.Verifier.WiringCover (Layout)
open Dsig.Verifier.WiringCSound (u_add u_ofNat)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine.IntMulSound (scRunC scStratC scRun_stratC)
open Dsig.Spine.Wiring (wiringWeight wiringTarget defects blockTab blockSum wiring_rearrangement)

set_option autoImplicit false

/-! ## Counting -/

section count

variable {α : Type}

theorem filter_len_mono (p q : α → Bool) : ∀ l : List α, (∀ x ∈ l, p x = true → q x = true) →
    (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    have ih := filter_len_mono p q l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.filter_cons]
    cases hp : p x
    · cases hq : q x <;> simp <;> omega
    · rw [h x List.mem_cons_self hp]; simp; omega

theorem filter_const_len (S : List α) (c : Nat) (q : Bool) :
    ((tuples S c).filter (fun _ => q)).length = if q then (tuples S c).length else 0 := by
  cases q
  · simp
  · simp

/-- **A middle stage.** If for every first stage `pre` of `a` challenges the next `b` reach `E pre`
on at most a `Y / |S|` fraction, then over `a + (b + c)` challenges, `E` of the first `a` and the
`b` after them holds on at most a `Y / |S|` fraction. -/
theorem count_mid (S : List α) (a b c Y : Nat) (E : List α → List α → Bool)
    (h : ∀ pre, pre ∈ tuples S a → ((tuples S b).filter (E pre)).length * S.length ≤ Y * S.length ^ b) :
    ((tuples S (a + (b + c))).filter (fun x => E (x.take a) ((x.drop a).take b))).length * S.length
      ≤ Y * S.length ^ (a + (b + c)) := by
  rw [tuples_append_count]
  have hin : ∀ pre, pre ∈ tuples S a →
      ((tuples S (b + c)).filter (fun s => E ((pre ++ s).take a) (((pre ++ s).drop a).take b))).length
        = ((tuples S b).filter (E pre)).length * (tuples S c).length := by
    intro pre hpre
    have hl := tuples_length S a pre hpre
    rw [tuples_append_count]
    have e : ∀ mid, mid ∈ tuples S b →
        ((tuples S c).filter (fun s' => E ((pre ++ (mid ++ s')).take a) (((pre ++ (mid ++ s')).drop a).take b))).length
          = if E pre mid then (tuples S c).length else 0 := by
      intro mid hmid
      have hm := tuples_length S b mid hmid
      rw [← filter_const_len S c (E pre mid)]
      congr 2
      funext s'
      rw [List.take_left' hl, List.drop_left' hl, List.take_left' hm]
    rw [List.map_congr_left e]
    clear e
    induction tuples S b with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases E pre x <;> simp [ih, Nat.succ_mul, Nat.add_comm]
  rw [List.map_congr_left hin]
  have hs := sum_split (tuples S a) (fun _ => false)
    (fun pre => ((tuples S b).filter (E pre)).length * (tuples S c).length)
    ((tuples S b).length * (tuples S c).length) (Y * S.length ^ b * S.length ^ c) S.length
    (fun _ _ => Nat.mul_le_mul_right _ (List.length_filter_le _ _))
    (fun pre hpre _ => by
      have h1 := Nat.mul_le_mul_right (S.length ^ c) (h pre hpre)
      have h2 := tuples_length_le S c
      calc ((tuples S b).filter (E pre)).length * (tuples S c).length * S.length
          = ((tuples S b).filter (E pre)).length * S.length * (tuples S c).length := by
            rw [Nat.mul_assoc, Nat.mul_comm (tuples S c).length, ← Nat.mul_assoc]
        _ ≤ ((tuples S b).filter (E pre)).length * S.length * S.length ^ c := Nat.mul_le_mul_left _ h2
        _ ≤ Y * S.length ^ b * S.length ^ c := h1)
  have hf0 : ((tuples S a).filter (fun _ => false)).length = 0 := by simp
  rw [hf0, Nat.zero_mul, Nat.zero_add] at hs
  have h3 := Nat.mul_le_mul_right (Y * S.length ^ b * S.length ^ c) (tuples_length_le S a)
  calc _ ≤ (tuples S a).length * (Y * S.length ^ b * S.length ^ c) := hs
    _ ≤ S.length ^ a * (Y * S.length ^ b * S.length ^ c) := h3
    _ = Y * S.length ^ (a + (b + c)) := by
      rw [Nat.pow_add, Nat.pow_add]; ac_rfl

end count

/-! ## A block's table point -/

section point

variable {F : Type} [LawfulCommRing F]

theorem bitIndex_testBit : ∀ (m s : Nat), bitIndex ((List.range m).map fun k => s.testBit k) = s % 2 ^ m
  | 0, s => by simp [bitIndex, Nat.mod_one]
  | m + 1, s => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hf : ((fun k => s.testBit k) ∘ Nat.succ) = fun k => (s / 2).testBit k := by
      funext k
      simp only [Function.comp, Nat.succ_eq_add_one]
      rw [show s / 2 = s / 2 ^ 1 by rfl, Nat.testBit_div_two_pow]
    rw [hf]
    simp only [bitIndex]
    rw [bitIndex_testBit m (s / 2), Nat.testBit_zero, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mod_mul]
    have := Nat.mod_two_eq_zero_or_one s
    rcases this with h | h <;> simp [h]

/-- **A block's table point reads the block's own table.** For an aligned block of `v = |ρ|`
variables at `off` inside a table of `n` variables, the extension at `ρ ‖ bits(off / 2^v)` is the
extension of the block's table `y ↦ f(off + y)` at `ρ`. -/
theorem mle_block (f : Nat → F) (ρ : List F) (off n v : Nat) (hρ : ρ.length = v) (hal : off % 2 ^ v = 0)
    (hin : off + 2 ^ v ≤ 2 ^ n) (hv : v ≤ n) :
    mle f (ρ ++ (List.range (n - v)).map fun k => (bitVal ((off / 2 ^ v).testBit k) : F))
      = mle (fun y => f (off + y)) ρ := by
  subst hρ
  have hb : (List.range (n - ρ.length)).map (fun k => (bitVal ((off / 2 ^ ρ.length).testBit k) : F))
      = ((List.range (n - ρ.length)).map fun k => (off / 2 ^ ρ.length).testBit k).map bitVal := by
    rw [List.map_map]; rfl
  rw [hb]
  show foldAll f (ρ ++ _) 0 = _
  rw [foldAll_append, foldAll_bits, bitIndex_testBit, foldAll_eq_mle_low]
  simp only [List.length_map, List.length_range, Nat.mul_zero, Nat.add_zero]
  have hsel : off / 2 ^ ρ.length % 2 ^ (n - ρ.length) = off / 2 ^ ρ.length := by
    apply Nat.mod_eq_of_lt
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hv]
    have := Nat.two_pow_pos ρ.length
    omega
  rw [hsel]
  congr 1
  funext lo
  show f (lo + 2 ^ ρ.length * (off / 2 ^ ρ.length)) = f (off + lo)
  congr 1
  have := Nat.div_add_mod off (2 ^ ρ.length)
  omega

end point

/-! ## The receiver over every challenge tuple -/

section sound

variable {F : Type} [LawfulIntegralDomain F]

/-- The environment with the challenges `ch`. -/
def withCh (env : Env F) (ch : List F) : Env F := { env with ch := ch }

/-- The largest of `f 0 .. f (j - 1)`. -/
def vMax (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => max (vMax f j) (f j)

theorem le_vMax (f : Nat → Nat) : ∀ (N i : Nat), i < N → f i ≤ vMax f N
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, i, h => by
    simp only [vMax]
    rcases Nat.lt_or_ge i N with h' | h'
    · exact Nat.le_trans (le_vMax f N i h') (Nat.le_max_left _ _)
    · rw [show i = N by omega]; exact Nat.le_max_right _ _

theorem vB_ch (env : Env F) (ch : List F) (bw : UInt64) : vB (withCh env ch) bw = vB env bw := rfl

theorem blocksOk_ch (env : Env F) (ch : List F) (n bw nB : UInt64) :
    ∀ (m : Nat) (i : UInt64), nB.toNat - i.toNat = m →
      blocksOk (H := Model (withCh env ch)) n bw nB i = blocksOk (H := Model env) n bw nB i
  | 0, i, hm => by
    have h : ¬ i < nB := fun h => by have := UInt64.lt_iff_toNat_lt.1 h; omega
    conv => lhs; rw [blocksOk, dite_eq_right_of_eq_false (eq_false h)]
    conv => rhs; rw [blocksOk, dite_eq_right_of_eq_false (eq_false h)]
  | m + 1, i, hm => by
    have h : i < nB := UInt64.lt_iff_toNat_lt.2 (by omega)
    have hi1 : (i + 1).toNat = i.toNat + 1 := toNat_succ' h
    conv => lhs; rw [blocksOk, dite_eq_left_of_eq_true (eq_true h)]
    conv => rhs; rw [blocksOk, dite_eq_left_of_eq_true (eq_true h)]
    rw [blocksOk_ch env ch n bw nB m (i + 1) (by omega)]
    rfl

/-- Whether the receiver takes the words and blocks does not read the challenges. -/
theorem recvOk_ch (env : Env F) (hw : WordsOk env.w) (hok : (decode env.w).ok) (ch : List F) (bw nB : UInt64) :
    recvOk (H := Model (withCh env ch)) bw nB = recvOk (H := Model env) bw nB := by
  unfold recvOk
  rw [(muOf_mu (withCh env ch) hw hok).1, (muOf_mu env hw hok).1, blocksOk_ch env ch _ bw nB nB.toNat 0 (by simp)]
  rfl

theorem rOf_ch (env : Env F) (r ρs : List F) (mu : Nat) (hr : r.length = mu) :
    rOf (withCh env (r ++ ρs)) mu = r := by
  refine List.ext_getElem (by simp [rOf, hr]) (fun k h1 h2 => ?_)
  simp [rOf, withCh, List.getD_eq_getElem?_getD, List.getElem?_append_left (show k < r.length by omega),
    List.getElem?_eq_getElem h2]

omit [LawfulIntegralDomain F] in
theorem take_ch {F : Type} (r ρs : List F) (mu a : Nat) (hr : r.length = mu) :
    (r ++ ρs).take (mu + a) = r ++ ρs.take a := by
  rw [List.take_append, hr, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]

theorem share_ch (env : Env F) (r ρs : List F) (mu j : Nat) (hr : r.length = mu) :
    share (withCh env (r ++ ρs)) mu j = (env.P r 0).getD j zero := by
  unfold share withCh
  dsimp only
  rw [show mu = mu + 0 by rfl, take_ch r ρs mu 0 hr, List.take_zero, List.append_nil]

theorem rhoB_ch (env : Env F) (bw : UInt64) (r ρs : List F) (mu j : Nat) (hr : r.length = mu)
    (hj : psum (vB env bw) j + vB env bw j ≤ ρs.length) :
    rhoB (withCh env (r ++ ρs)) bw mu j = (ρs.drop (psum (vB env bw) j)).take (vB env bw j) := by
  refine List.ext_getElem (by simp [rhoB, vB_ch]; omega) (fun k h1 h2 => ?_)
  simp only [rhoB, vB_ch, List.length_map, List.length_range] at h1
  simp only [rhoB, dB, vB_ch]
  simp only [withCh, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hr, show mu + psum (vB env bw) j + k - mu = psum (vB env bw) j + k by omega,
    List.getElem?_eq_getElem (by omega)]
  rfl

theorem Qb_ch (env : Env F) (bw : UInt64) (r ρs : List F) (mu j : Nat) (hr : r.length = mu) (pref : List F) :
    Qb (withCh env (r ++ ρs)) bw mu j pref = env.P (r ++ ρs.take (psum (vB env bw) j) ++ pref) 1 := by
  unfold Qb withCh dB
  dsimp only
  rw [take_ch r ρs mu _ hr]
  rfl

/-- **Soundness of the definition that runs.** Over the challenges `ch ∈ S^(μ + Σ_B v_B)` that
`WiringC.receive` draws (the `μ` of `r`, then each block's `v_B`), run against any prover strategy
`env.P`, on the statement words `env.w` whose wiring `W = decode env.w` fails on the table bits
`m`: the tuples on which the compiled receiver accepts and every claim it returns, `(ρ_B ‖
bits(sel_B), value_B)`, is true of `m` (`value_B = m~(ρ_B ‖ bits(sel_B))`) are at most
`(μ + 2 v_max) |S|^(μ + Σ v_B) / |S|`, `v_max` the largest block's variables.

The bound is the composition, at the transcript's split `r ‖ ρ_1 ‖ … ‖ ρ_nB`
(`Dsig.Piop.Twist.count_compose`): the `r` at which `Σ_x W_r(x) m(x)` meets the target are at most
`μ |S|^μ / |S|` (`WiringSpec.sum_eq_target_count`); at any other `r`, an accepting run has passed
the target check, so the shares sum to the target, and `WiringCover.slab_wiring_blocks_sound`
names a block `i` whose share is false; for every challenge prefix before block `i`, block `i`'s
rounds (the full-form strategy `scStratC` of the compressed messages) end at
`W~_i(ρ_i) m~_i(ρ_i)` on at most `2 v_i |S|^(v_i) / |S|` of the `ρ_i`, and an accepting run whose
claim `i` is true ends there (`receive_model`, `mle_block`). The `r` and the shares are not
assumed: `hnonzero` and `htotal` of `slab_wiring_blocks_sound` are derived at each `r`.

Hypotheses and who discharges them: `Char2 F` (true of `GF(2^320)`); `hw`, `hok`: Rust's
`Wiring::check_evaluable` and `Wiring::validate_bounds`, run by `Wiring::header_in` before the
compiled receiver (not compiled checks); `hrecv`: `receive`'s own first check; `hL`, `hbits`: the
layout is the key's (its segments aligned, inside the table, disjoint; `L.bitVars` is the table
the words were built for); `hnB`, `hblk`: the blocks after word `bw` are `W.blocks L`, the touched
blocks of the layout's cover, which `Wiring::verify_bound` builds with `touched_blocks(cover)`;
`hS`: the challenge set has no repeats; `hfail`: the wiring fails on `m`. The prover strategy is
arbitrary. -/
theorem receive_sound [DecidableEq F] (h2 : Char2 F) (env : Env F) (hw : WordsOk env.w)
    (hok : (decode env.w).ok) (bw nB : UInt64) (hrecv : recvOk (H := Model env) bw nB = true)
    (L : Layout) (hL : L.ok) (hbits : L.bitVars = (decode env.w).bitVars)
    (hnB : nB.toNat = ((decode env.w).blocks L).length)
    (hblk : ∀ j, j < nB.toNat →
      (blkOff (H := Model env) bw (UInt64.ofNat j)).toNat = (((decode env.w).blocks L).getD j (0, 0)).1 ∧
      vB env bw j = (((decode env.w).blocks L).getD j (0, 0)).2)
    (S : List F) (hS : S.Nodup) (m : Nat → Bool) (hfail : ¬ (decode env.w).Holds m) :
    ((tuples S (dB env bw (decode env.w).mu nB.toNat)).filter (fun ch =>
        (receive (H := Model (withCh env ch)) (⟨[], 0, true⟩ : St F) bw nB).ok
          && decide (∀ j, j < nB.toNat → valB (withCh env ch) bw (decode env.w).mu j
              = mle (fun x => bitVal (m x))
                  (fullB (withCh env ch) bw (decode env.w).bitVars (decode env.w).mu j)))).length * S.length
      ≤ ((decode env.w).mu + 2 * vMax (vB env bw) nB.toNat) * S.length ^ (dB env bw (decode env.w).mu nB.toNat) := by
  have hV : dB env bw (decode env.w).mu nB.toNat = (decode env.w).mu + psum (vB env bw) nB.toNat := rfl
  rw [hV]
  have hr' := hrecv
  simp only [recvOk, Bool.and_eq_true, decide_eq_true_eq] at hr'
  obtain ⟨⟨⟨-, hn64⟩, -⟩, hbl⟩ := hr'
  have hv := blocksOk_model env (env.w 0) bw nB nB.toNat 0 (by simp) hbl
  have hbitsW : (decode env.w).bitVars = (env.w 0).toNat := rfl
  refine count_compose S (decode env.w).mu (psum (vB env bw) nB.toNat) (decode env.w).mu
    (2 * vMax (vB env bw) nB.toNat)
    (fun r => decide (sumTo (fun x => mul (wiringWeight (decode env.w).constraints r x) (bitVal (m x)))
      (2 ^ (decode env.w).bitVars) = (decode env.w).target r)) _
    (WiringSpec.sum_eq_target_count h2 S hS (decode env.w) hok m hfail) ?_
  intro r hr hAr
  have hrl : r.length = (decode env.w).mu := tuples_length S _ r hr
  have hsh : ∀ ρs : List F, share (withCh env (r ++ ρs)) (decode env.w).mu = fun j => (env.P r 0).getD j zero :=
    fun ρs => funext fun j => share_ch env r ρs _ j hrl
  by_cases htot : sumTo (fun j => (env.P r 0).getD j zero) nB.toNat = (decode env.w).target r
  · -- a false share, by the block-split soundness at this `r`
    have hnz : mle (defects (fun x => bitVal (m x)) (decode env.w).constraints) r ≠ zero := by
      intro h0
      have hA' : ¬ sumTo (fun x => mul (wiringWeight (decode env.w).constraints r x) (bitVal (m x)))
          (2 ^ (decode env.w).bitVars) = (decode env.w).target r := by simpa using hAr
      apply hA'
      rw [wiring_rearrangement _ _ r _ (by rw [WiringSpec.length_constraints _ hok, hrl]; exact Nat.le_refl _)
        (WiringSpec.constraints_inBounds _ hok)] at h0
      rw [WiringSpec.target_eq h2 _ hok r hrl]
      exact eq_of_sub_eq_zero h0
    obtain ⟨i, hi, -, hcnt⟩ := WiringCover.slab_wiring_blocks_sound h2 S hS (decode env.w) hok L hL hbits
      (fun x => bitVal (m x)) r hrl hnz (fun j => (env.P r 0).getD j zero) (by rw [← hnB]; exact htot)
    have hiN : i < nB.toNat := by rw [hnB]; exact hi
    obtain ⟨hoff, hvi⟩ := hblk i hiN
    have hvin : vB env bw i ≤ (decode env.w).bitVars := by rw [hbitsW]; exact hv i (Nat.zero_le _) hiN
    -- the block lies aligned inside the table
    have hmemB : ((decode env.w).blocks L).getD i (0, 0) ∈ (decode env.w).blocks L := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    have hmemC := (List.mem_filter.1 hmemB).1
    have hal := WiringCover.cover_aligned L hL _ hmemC
    have hin := (WiringCover.tiles_mem (WiringCover.cover_tiles L hL) _ hmemC).2
    rw [hbits, ← hvi] at hin
    rw [← hvi] at hal
    have hal' : (((decode env.w).blocks L).getD i (0, 0)).1 % 2 ^ vB env bw i = 0 := Nat.mod_eq_zero_of_dvd hal
    -- the challenges after `r`, split at block `i`
    have hmono := psum_mono (vB env bw) (show i + 1 ≤ nB.toNat by omega)
    simp only [psum] at hmono
    have hsplit : psum (vB env bw) nB.toNat = psum (vB env bw) i + (vB env bw i
        + (psum (vB env bw) nB.toNat - psum (vB env bw) i - vB env bw i)) := by omega
    rw [hsplit]
    have hfin := count_mid S (psum (vB env bw) i) (vB env bw i)
      (psum (vB env bw) nB.toNat - psum (vB env bw) i - vB env bw i) (2 * vB env bw i)
      (fun pre ρ => decide (scRun (fun pref => (⟨scStratC (fun p _ => env.P (r ++ pre ++ p) 1) 1 2
          ((env.P r 0).getD i zero) pref 1⟩ : UniPoly F)) (fun _ => 2) [] ((env.P r 0).getD i zero) ρ
        = some (mul (mle (blockTab (wiringWeight (decode env.w).constraints r)
              (fun j => (((decode env.w).blocks L).getD j (0, 0)).1) i) ρ)
            (mle (blockTab (fun x => bitVal (m x)) (fun j => (((decode env.w).blocks L).getD j (0, 0)).1) i) ρ))))
      (fun pre _ => by
        have := hcnt (fun pref => (⟨scStratC (fun p _ => env.P (r ++ pre ++ p) 1) 1 2
          ((env.P r 0).getD i zero) pref 1⟩ : UniPoly F))
        rw [← hvi] at this
        exact this)
    refine Nat.le_trans (Nat.mul_le_mul_right _ (filter_len_mono _ _ _ (fun ρs hρs hB => ?_)))
      (Nat.le_trans hfin (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (le_vMax _ _ _ hiN))))
    -- an accepting run with true claims ends block `i`'s rounds at the true product
    have hρl := tuples_length S _ ρs hρs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
    obtain ⟨hok7, hclaims⟩ := hB
    have hrm := (receive_model h2 (withCh env (r ++ ρs)) hw hok bw nB (by rw [recvOk_ch env hw hok]; exact hrecv)
      (by unfold dB; rw [vB_ch]; simp only [withCh, List.length_append, hrl, hρl]; omega)).2.1 hok7
    have hb := hrm.2 i hiN
    have hcl := hclaims i hiN
    have hdw : (withCh env (r ++ ρs)).w = env.w := rfl
    have hQ : Qb (withCh env (r ++ ρs)) bw (decode env.w).mu i
        = fun pref => env.P (r ++ ρs.take (psum (vB env bw) i) ++ pref) 1 :=
      funext fun pref => Qb_ch env bw r ρs _ i hrl pref
    have hρi : rhoB (withCh env (r ++ ρs)) bw (decode env.w).mu i
        = (ρs.drop (psum (vB env bw) i)).take (vB env bw i) := rhoB_ch env bw r ρs _ i hrl (by omega)
    have hfull : fullB (withCh env (r ++ ρs)) bw (decode env.w).bitVars (decode env.w).mu i
        = (ρs.drop (psum (vB env bw) i)).take (vB env bw i) ++ (List.range ((decode env.w).bitVars - vB env bw i)).map
            fun k => (bitVal (((((decode env.w).blocks L).getD i (0, 0)).1 / 2 ^ vB env bw i).testBit k) : F) := by
      unfold fullB
      rw [hρi, vB_ch]
      congr 3
      funext k
      congr 2
      show (shr (blkOff (H := Model env) bw (UInt64.ofNat i)) (blkVars (H := Model env) bw (UInt64.ofNat i))).toNat = _
      rw [shr_toNat, hoff]
      rfl
    have hρlen : ((ρs.drop (psum (vB env bw) i)).take (vB env bw i)).length = vB env bw i := by simp; omega
    simp only [hdw] at hb hcl
    rw [hQ, hρi, hfull, share_ch env r ρs _ i hrl, rOf_ch env r ρs _ hrl] at hb
    rw [hfull] at hcl
    rw [WiringSpec.weightAt_eq_mle h2 _ hok r _ hrl (by simp [hρlen]; omega), hcl,
      mle_block _ _ _ _ _ hρlen hal' hin hvin, mle_block _ _ _ _ _ hρlen hal' hin hvin] at hb
    simp only [decide_eq_true_eq]
    rw [scRun_stratC (fun p _ => env.P (r ++ ρs.take (psum (vB env bw) i) ++ p) 1) 1 2 (by decide)
      ((env.P r 0).getD i zero) _ [] ((env.P r 0).getD i zero) rfl]
    rw [hb]
    rfl
  · -- the target check fails at this `r`: no run accepts
    have hnil : (tuples S (psum (vB env bw) nB.toNat)).filter (fun ρs =>
        (receive (H := Model (withCh env (r ++ ρs))) (⟨[], 0, true⟩ : St F) bw nB).ok
          && decide (∀ j, j < nB.toNat → valB (withCh env (r ++ ρs)) bw (decode env.w).mu j
              = mle (fun x => bitVal (m x))
                  (fullB (withCh env (r ++ ρs)) bw (decode env.w).bitVars (decode env.w).mu j))) = [] := by
      refine List.filter_eq_nil_iff.2 (fun ρs hρs hB => ?_)
      have hρl := tuples_length S _ ρs hρs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
      have hrm := (receive_model h2 (withCh env (r ++ ρs)) hw hok bw nB (by rw [recvOk_ch env hw hok]; exact hrecv)
        (by unfold dB; rw [vB_ch]; simp only [withCh, List.length_append, hrl, hρl]; omega)).2.1 hB.1
      have ht := hrm.1
      have hdw : (withCh env (r ++ ρs)).w = env.w := rfl
      simp only [hdw] at ht
      rw [hsh ρs, rOf_ch env r ρs _ hrl] at ht
      exact htot (eq_of_add_eq_zero h2 _ _ ht).symm
    rw [hnil]
    simp

#assert_std_axioms count_mid mle_block receive_sound

end sound

end Dsig.Verifier.WiringCRunSound
