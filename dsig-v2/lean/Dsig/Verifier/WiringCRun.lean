import Dsig.Verifier.WiringCDyn

/-! # The compiled wiring receiver at the model: what its verdict says

`Dsig.Verifier.WiringC.receive` is what `dsig-slab` runs for the wiring after its header
(`wiring_lean::receive`, called by `Wiring::verify_bound`). At the model of
`Dsig.Verifier.WiringCDyn` (a prover strategy `P` and the challenges `ch` in the order drawn):

* `recvBlocks_model`: from block `i` on, each block pushes its share, its rounds and its value;
  the rounds end at `scRunC` of the block's messages along its challenges `ρ_B` (`rhoB`).
* `checkBlocks_model`: the checks extend the scratch list, and if they leave the verdict true,
  every block's last claim is its value times the wiring's weight `(decode w).weightAt r (ρ_B ‖
  bits(sel_B))` (`fullB`).
* `pushValues_model`: the values are pushed in block order.
* `receive_model`: started on an empty list, if `receive` accepts then the target check
  `target(r) + Σ_B s_B = 0` holds at the first `μ` challenges `r` and every block's compressed
  rounds from its share end at `weightAt r (fullB) · value`, and conversely; the run always ends
  its scratch list with the blocks' values, which are the claims `(fullB, value)` it returns.
  `receive_iff` states the equivalence, under the scratch bound of `checkBlocks`'s guard.

Hypotheses and who discharges them. `Char2 F` holds of `GF(2^320)`. `recvOk` is `receive`'s own
first check (a statement that fails it fails the evaluation). `WordsOk env.w` and
`(decode env.w).ok` are checked in Rust, not in compiled code: `Wiring::check_evaluable` (at least
6 and at most 64 table variables, the six lists below `2^32`, the descriptors below `2^16`) and
`Wiring::validate_bounds` (every position inside the table), both run by `Wiring::header_in`
before the compiled receiver. `hch`: the challenge list holds every challenge the run draws (the
model's reading of the transcript). That the Rust operations compute the model's is the contract
of `dsig-slab/src/wiring_lean.rs` and `intmul_lean.rs` (`WiringCDyn`'s module documentation). -/

namespace Dsig.Verifier.WiringCRun

open Dsig.Verifier.WiringC hiding zero one bit eqBit
open Dsig.Verifier.WiringCDyn
open Dsig.Verifier.WiringCWords (WordsOk decode muOf_eq)
open Dsig.Verifier.WiringSpec (Wiring)
open Dsig.Verifier.WiringCSound (vec u_add u_sub u_ofNat u_mul)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine.IntMulSound (scRunC)

set_option autoImplicit false

section defs

variable {F : Type} [LawfulCommRing F]

/-- `Σ_{k < j} f k`. -/
def psum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => psum f j + f j

theorem psum_mono (f : Nat → Nat) {i j : Nat} (h : i ≤ j) : psum f i ≤ psum f j := by
  induction j with
  | zero => rw [Nat.le_zero.1 h]; exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
    · rw [show i = j + 1 by omega]; exact Nat.le_refl _

/-- Block `j`'s variables as the code reads them (`blkVars`). -/
noncomputable def vB (env : Env F) (bw : UInt64) (j : Nat) : Nat := (blkVars (H := Model env) bw (UInt64.ofNat j)).toNat

/-- The challenges drawn before block `j`'s rounds: the `μ` of `r`, then the blocks' before it. -/
noncomputable def dB (env : Env F) (bw : UInt64) (mu j : Nat) : Nat := mu + psum (vB env bw) j

/-- The scratch entries blocks `0 .. j` take: the share, four per round, the value. -/
noncomputable def eB (env : Env F) (bw : UInt64) (j : Nat) : Nat := psum (fun k => 4 * vB env bw k + 2) j

/-- The first `μ` challenges: the constraint point `r`. -/
noncomputable def rOf (env : Env F) (mu : Nat) : List F := (List.range mu).map fun k => env.ch.getD k zero

/-- Block `j`'s challenges `ρ_B`. -/
noncomputable def rhoB (env : Env F) (bw : UInt64) (mu j : Nat) : List F :=
  (List.range (vB env bw j)).map fun k => env.ch.getD (dB env bw mu j + k) zero

/-- Block `j`'s share (message `0` after `r`). -/
noncomputable def share (env : Env F) (mu j : Nat) : F := (env.P (env.ch.take mu) 0).getD j zero

/-- Block `j`'s round messages (tag `1`), after its challenges `pref`. -/
noncomputable def Qb (env : Env F) (bw : UInt64) (mu j : Nat) (pref : List F) : List F :=
  env.P (env.ch.take (dB env bw mu j) ++ pref) 1

/-- Block `j`'s value (message `2` after its rounds). -/
noncomputable def valB (env : Env F) (bw : UInt64) (mu j : Nat) : F :=
  (env.P (env.ch.take (dB env bw mu (j + 1))) 2).getD 0 zero

/-- Block `j`'s selector: its offset over `2^v`. -/
noncomputable def selB (env : Env F) (bw : UInt64) (j : Nat) : UInt64 :=
  shr (blkOff (H := Model env) bw (UInt64.ofNat j)) (blkVars (H := Model env) bw (UInt64.ofNat j))

/-- Block `j`'s table point `ρ_B ‖ bits(sel_B)` of `n` coordinates (`block_table_point`). -/
noncomputable def fullB (env : Env F) (bw : UInt64) (n mu j : Nat) : List F :=
  rhoB env bw mu j ++ (List.range (n - vB env bw j)).map fun k => bitVal ((selB env bw j).toNat.testBit k)

theorem dB_succ (env : Env F) (bw : UInt64) (mu j : Nat) : dB env bw mu (j + 1) = dB env bw mu j + vB env bw j := by
  simp only [dB, psum]; omega

theorem eB_succ (env : Env F) (bw : UInt64) (j : Nat) : eB env bw (j + 1) = eB env bw j + (4 * vB env bw j + 2) := rfl

theorem rhoB_length (env : Env F) (bw : UInt64) (mu j : Nat) : (rhoB env bw mu j).length = vB env bw j := by
  simp [rhoB]

/-- The first `D + k` challenges are the first `D` and the `k` after them. -/
theorem take_add (ch : List F) (D k : Nat) (h : D + k ≤ ch.length) :
    ch.take (D + k) = ch.take D ++ (List.range k).map fun u => ch.getD (D + u) zero := by
  rw [List.take_add]
  congr 1
  refine List.ext_getElem (by simp; omega) (fun u h1 h2 => ?_)
  simp only [List.length_map, List.length_range] at h2
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

end defs

section loops

variable {F : Type} [LawfulIntegralDomain F]

theorem getD_append_left' (a b : List F) (i : Nat) (h : i < a.length) : (a ++ b).getD i zero = a.getD i zero := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem toNat_succ'' {j k : UInt64} (h : j < k) : (j + 1).toNat = j.toNat + 1 := toNat_succ' h

/-- **The blocks' rounds.** From block `i`, with the shares at `sb` in the list and `d` the
challenges drawn before block `i`, `recvBlocks` keeps the verdict, draws every remaining block's
challenges, extends the list by the blocks' `4 v + 2` entries each, and block `j`'s entries end
with its last claim `scRunC (Qb j) 2 [] s_j ρ_j` and its value. -/
theorem recvBlocks_model (h2 : Char2 F) (env : Env F) (bw sb nB : UInt64) (mu : Nat)
    (hv : ∀ j, j < nB.toNat → vB env bw j ≤ 63) (hch : dB env bw mu nB.toNat ≤ env.ch.length) :
    ∀ (m : Nat) (i : UInt64) (t : St F), nB.toNat - i.toNat = m → i.toNat ≤ nB.toNat →
      t.d = dB env bw mu i.toNat → t.s.length + (eB env bw nB.toNat - eB env bw i.toNat) < 2 ^ 40 →
      sb.toNat + nB.toNat ≤ t.s.length →
      (∀ j, i.toNat ≤ j → j < nB.toNat → t.s.getD (sb.toNat + j) zero = share env mu j) →
      (recvBlocks (H := Model env) sb bw nB i t).ok = t.ok ∧
      (recvBlocks (H := Model env) sb bw nB i t).d = dB env bw mu nB.toNat ∧
      (∃ mid, (recvBlocks (H := Model env) sb bw nB i t).s = t.s ++ mid) ∧
      (recvBlocks (H := Model env) sb bw nB i t).s.length
        = t.s.length + (eB env bw nB.toNat - eB env bw i.toNat) ∧
      ∀ j, i.toNat ≤ j → j < nB.toNat →
        (recvBlocks (H := Model env) sb bw nB i t).s.getD
            (t.s.length + (eB env bw j - eB env bw i.toNat) + 4 * vB env bw j) zero
          = scRunC (Qb env bw mu j) 2 [] (share env mu j) (rhoB env bw mu j) ∧
        (recvBlocks (H := Model env) sb bw nB i t).s.getD
            (t.s.length + (eB env bw j - eB env bw i.toNat) + 4 * vB env bw j + 1) zero
          = valB env bw mu j
  | 0, i, t, hm, hi, hd, _, _, _ => by
    have h : ¬ i < nB := fun h => by have := UInt64.lt_iff_toNat_lt.1 h; omega
    rw [recvBlocks, dite_eq_right_of_eq_false (eq_false h)]
    have hin : i.toNat = nB.toNat := by omega
    refine ⟨rfl, by rw [hd, hin], ⟨[], by simp⟩, by rw [hin]; simp, fun j hj1 hj2 => by omega⟩
  | m + 1, i, t, hm, hi, hd, hlen, hsb, hsh => by
    have h : i < nB := UInt64.lt_iff_toNat_lt.2 (by omega)
    have hi1 : (i + 1).toNat = i.toNat + 1 := toNat_succ' h
    have hvi : (blkVars (H := Model env) bw i).toNat = vB env bw i.toNat := by
      unfold vB; rw [UInt64.ofNat_toNat]
    have hvi63 := hv i.toNat (by omega)
    have hmono : eB env bw (i.toNat + 1) ≤ eB env bw nB.toNat :=
      psum_mono (fun k => 4 * vB env bw k + 2) (show i.toNat + 1 ≤ nB.toNat by omega)
    have hE1 := eB_succ env bw i.toNat
    have hdmono := psum_mono (vB env bw) (show i.toNat + 1 ≤ nB.toNat by omega)
    have hD1 := dB_succ env bw mu i.toNat
    have hdle : dB env bw mu (i.toNat + 1) ≤ dB env bw mu nB.toNat := by unfold dB; omega
    have hsbi : (sb + i).toNat = sb.toNat + i.toNat := u_add (by omega)
    have hshare : (t.s.getD (sb + i).toNat zero : F) = share env mu i.toNat := by
      rw [hsbi]; exact hsh i.toNat (Nat.le_refl _) (by omega)
    -- the rounds
    have hr := rounds_model (env := env) h2 (Qb env bw mu i.toNat) (rhoB env bw mu i.toNat) []
      ({ s := t.s ++ [share env mu i.toNat], d := t.d, ok := t.ok } : St F) (blkVars (H := Model env) bw i)
      (by rw [hvi, rhoB_length]) (by simp [rhoB_length]; unfold eB at hlen; omega)
      (fun j hj => by
        simp only [rhoB, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by simpa [rhoB_length] using hj),
          Option.map_some, Option.getD_some, hd])
      (fun j hj => by
        simp only [rhoB_length] at hj
        simp only [Qb, List.nil_append, hd, rhoB]
        rw [take_add env.ch _ _ (by rw [hD1] at hdle; omega), ← List.map_take, List.take_range, Nat.min_eq_left (by omega)])
    obtain ⟨hd4, hok4, hl4, ⟨mid4, hmid4⟩, hlast4⟩ := hr
    have hlast' : last (t.s ++ [share env mu i.toNat]) = share env mu i.toNat := by simp [last]
    rw [hlast'] at hlast4
    simp only [rhoB_length, List.length_append, List.length_cons, List.length_nil] at hd4 hl4
    generalize hR : rounds (H := Model env) (blkVars (H := Model env) bw i)
      ({ s := t.s ++ [share env mu i.toNat], d := t.d, ok := t.ok } : St F) = R at hd4 hok4 hl4 hmid4 hlast4
    have hRd : R.d = dB env bw mu (i.toNat + 1) := by rw [hd4, hd, hD1]
    -- the value
    have hval : RecvOps.recv (H := Model env) R 2 1 = { s := R.s ++ [valB env bw mu i.toNat], d := R.d, ok := R.ok } := by
      rw [recv_def]
      simp only [show (1 : UInt64).toNat = 1 from rfl, show (2 : UInt64).toNat = 2 from rfl, List.range_one,
        List.map_cons, List.map_nil, hRd, valB]
    have hstep : recvBlocks (H := Model env) sb bw nB i t
        = recvBlocks (H := Model env) sb bw nB (i + 1) { s := R.s ++ [valB env bw mu i.toNat], d := R.d, ok := R.ok } := by
      rw [recvBlocks, dite_eq_left_of_eq_true (eq_true h)]
      simp only [push_def, get_def, hshare, hR, hval]
    rw [hstep]
    have hRlen : (R.s ++ [valB env bw mu i.toNat]).length = t.s.length + (4 * vB env bw i.toNat + 2) := by
      simp [hl4]; omega
    have ih := recvBlocks_model h2 env bw sb nB mu hv hch m (i + 1)
      { s := R.s ++ [valB env bw mu i.toNat], d := R.d, ok := R.ok } (by rw [hi1]; omega) (by rw [hi1]; omega)
      (by rw [hi1]; exact hRd) (by dsimp only; rw [hRlen, hi1]; omega) (by dsimp only; rw [hRlen]; omega)
      (fun j hj1 hj2 => by
        dsimp only
        rw [hmid4, List.append_assoc, List.append_assoc, getD_append_left' _ _ _ (by omega)]
        exact hsh j (by rw [hi1] at hj1; omega) hj2)
    obtain ⟨iok, idd, ⟨mid, hmid⟩, ilen, ient⟩ := ih
    refine ⟨by rw [iok, hok4], idd, ⟨[share env mu i.toNat] ++ mid4 ++ [valB env bw mu i.toNat] ++ mid, by
      rw [hmid, hmid4]; simp⟩, by rw [ilen]; dsimp only; rw [hRlen, hi1]; omega, fun j hj1 hj2 => ?_⟩
    rcases Nat.lt_or_ge i.toNat j with hij | hij
    · have e := ient j (by rw [hi1]; omega) hj2
      have hoff : (R.s ++ [valB env bw mu i.toNat]).length + (eB env bw j - eB env bw (i + 1).toNat)
          = t.s.length + (eB env bw j - eB env bw i.toNat) := by
        have hm1 : eB env bw (i.toNat + 1) ≤ eB env bw j := psum_mono (fun k => 4 * vB env bw k + 2) (by omega)
        rw [hRlen, hi1]; rw [hE1] at hm1 ⊢; omega
      rw [hoff] at e
      exact e
    · have hj : j = i.toNat := by omega
      subst hj
      simp only [Nat.sub_self, Nat.add_zero]
      rw [hmid]
      constructor
      · rw [getD_append_left' _ _ _ (by simp; omega), getD_append_left' _ _ _ (by omega), ← hlast4]
        simp only [last, hl4]
        congr 1
        omega
      · rw [getD_append_left' _ _ _ (by rw [hRlen]; omega), List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [hl4]; omega), hl4,
          show t.s.length + 4 * vB env bw i.toNat + 1 - (t.s.length + (0 + 1) + 4 * vB env bw i.toNat) = 0 by omega]
        rfl

end loops

section check

variable {F : Type} [LawfulIntegralDomain F]

open Dsig.Verifier.WiringCDyn (focusPoint Env.fenv focusPoint_getD evalAt_focus vec_toNat_add)

theorem psum_le (f : Nat → Nat) (c : Nat) : ∀ j, (∀ k, k < j → f k ≤ c) → psum f j ≤ j * c
  | 0, _ => Nat.zero_le _
  | j + 1, h => by
    have := psum_le f c j (fun k hk => h k (by omega))
    have := h j (by omega)
    simp only [psum, Nat.succ_mul]; omega

theorem isZeroB_one : isZeroB (one : F) = false := by
  cases h : isZeroB (one : F)
  · rfl
  · exact absurd ((isZeroB_iff _).1 h) (fun e => LawfulIntegralDomain.zero_ne_one e.symm)

theorem eq_of_add_eq_zero (h2 : Char2 F) (a b : F) (h : add a b = zero) : a = b := by
  have := congrArg (fun x => add x b) h
  simp only [add_assoc, add_self_char2 h2, add_zero, LawfulCommRing.zero_add] at this
  exact this

theorem muOf_mu (env : Env F) (hw : WordsOk env.w) (hok : (decode env.w).ok) :
    muOf (Model env) = UInt64.ofNat (decode env.w).mu ∧ (decode env.w).mu < 64 := by
  rw [muOf_model]; exact WiringCWords.muOf_eq (env := env.wenv) hw hok

theorem vec_focus_r (ch : List F) (mu pb v sel : UInt64) :
    vec (focusPoint ch mu pb v sel) 0 mu = (List.range mu.toNat).map fun k => ch.getD k zero := by
  rw [vec_toNat_add _ _ _ (by simpa using mu.toNat_lt)]
  refine List.map_congr_left (fun u hu => ?_)
  have hu' := List.mem_range.1 hu
  rw [focusPoint_getD, WiringCSound.ite_t _ _ (by simp; omega)]
  simp

theorem vec_focus_rho (ch : List F) (mu pb v sel n : UInt64) (hmn : mu.toNat + n.toNat < 2 ^ 64)
    (hvn : v.toNat ≤ n.toNat) :
    vec (focusPoint ch mu pb v sel) mu n
      = (List.range v.toNat).map (fun k => ch.getD (pb.toNat + k) zero)
        ++ (List.range (n.toNat - v.toNat)).map (fun k => bitVal (sel.toNat.testBit k)) := by
  rw [vec_toNat_add _ _ _ hmn, show n.toNat = v.toNat + (n.toNat - v.toNat) by omega, List.range_add,
    List.map_append, List.map_map, Nat.add_sub_cancel_left]
  congr 1
  · refine List.map_congr_left (fun u hu => ?_)
    have hu' := List.mem_range.1 hu
    rw [focusPoint_getD, WiringCSound.ite_f _ _ (by omega), WiringCSound.ite_t _ _ (by omega)]
    congr 2; omega
  · refine List.map_congr_left (fun u hu => ?_)
    simp only [Function.comp]
    rw [focusPoint_getD, WiringCSound.ite_f _ _ (by omega), WiringCSound.ite_f _ _ (by omega)]
    congr 2; omega

/-- **The final checks.** From block `i`, whose entries start at `p0 + eB i` (block `j`'s claim and
value at `p0 + eB j + 4 v_j` and the entry after, `claims j`, `vals j`) and whose challenges at
`dB i`, `checkBlocks` extends the list, draws nothing, and if it leaves the verdict true then the verdict was true
and every block's claim is its value times `(decode w).weightAt r (fullB j)`. Hypotheses: `Char2 F`;
`hw`, `hok` (Rust's checks, the module documentation); `hv`, `hn64`, `hnB` (from `recvOk`); the
layout of the list as `recvBlocks_model` leaves it. -/
theorem checkBlocks_model (h2 : Char2 F) (env : Env F) (hw : WordsOk env.w) (hok : (decode env.w).ok)
    (bw nB : UInt64) (hv : ∀ j, j < nB.toNat → vB env bw j ≤ (env.w 0).toNat) (hn64 : (env.w 0).toNat < 64)
    (hnB : nB.toNat < 2 ^ 32) (p0 : Nat) (hp0 : p0 + eB env bw nB.toNat < 2 ^ 41) (claims vals : Nat → F) :
    ∀ (m : Nat) (i p pb : UInt64) (t : St F), nB.toNat - i.toNat = m → i.toNat ≤ nB.toNat →
      p.toNat = p0 + eB env bw i.toNat → pb.toNat = dB env bw (muOf (Model env)).toNat i.toNat →
      t.s.length < 2 ^ 62 → p0 + eB env bw nB.toNat ≤ t.s.length →
      (∀ j, i.toNat ≤ j → j < nB.toNat →
        t.s.getD (p0 + eB env bw j + 4 * vB env bw j) zero = claims j ∧
        t.s.getD (p0 + eB env bw j + 4 * vB env bw j + 1) zero = vals j) →
      ((∃ mid, (checkBlocks (H := Model env) (muOf (Model env)) (env.w 0) bw nB i p pb t).s = t.s ++ mid) ∧
        (checkBlocks (H := Model env) (muOf (Model env)) (env.w 0) bw nB i p pb t).d = t.d) ∧
      ((checkBlocks (H := Model env) (muOf (Model env)) (env.w 0) bw nB i p pb t).ok = true →
        t.ok = true ∧ ∀ j, i.toNat ≤ j → j < nB.toNat →
          claims j = mul ((decode env.w).weightAt (rOf env (muOf (Model env)).toNat)
            (fullB env bw (env.w 0).toNat (muOf (Model env)).toNat j)) (vals j)) ∧
      ((checkBlocks (H := Model env) (muOf (Model env)) (env.w 0) bw nB i p pb t).s.length < 2 ^ 58 →
        t.ok = true → (∀ j, i.toNat ≤ j → j < nB.toNat →
          claims j = mul ((decode env.w).weightAt (rOf env (muOf (Model env)).toNat)
            (fullB env bw (env.w 0).toNat (muOf (Model env)).toNat j)) (vals j)) →
        (checkBlocks (H := Model env) (muOf (Model env)) (env.w 0) bw nB i p pb t).ok = true)
  | 0, i, p, pb, t, hm, hi, _, _, _, _, _ => by
    have h : ¬ i < nB := fun h => by have := UInt64.lt_iff_toNat_lt.1 h; omega
    rw [checkBlocks, dite_eq_right_of_eq_false (eq_false h)]
    exact ⟨⟨⟨[], by simp⟩, rfl⟩, fun hok' => ⟨hok', fun j hj1 hj2 => by omega⟩, fun _ hok' _ => hok'⟩
  | m + 1, i, p, pb, t, hm, hi, hp, hpb, hlen, hcov, hent => by
    have h : i < nB := UInt64.lt_iff_toNat_lt.2 (by omega)
    have hi1 : (i + 1).toNat = i.toNat + 1 := toNat_succ' h
    obtain ⟨hmuE, hmu64⟩ := muOf_mu env hw hok
    have hmuN : (muOf (Model env)).toNat = (decode env.w).mu := by rw [hmuE]; exact u_ofNat (by omega)
    have hvi : (blkVars (H := Model env) bw i).toNat = vB env bw i.toNat := by
      unfold vB; rw [UInt64.ofNat_toNat]
    have hvi' := hv i.toNat (by omega)
    have hE1 := eB_succ env bw i.toNat
    have hmono : eB env bw (i.toNat + 1) ≤ eB env bw nB.toNat :=
      psum_mono (fun k => 4 * vB env bw k + 2) (show i.toNat + 1 ≤ nB.toNat by omega)
    have hdle : psum (vB env bw) i.toNat ≤ i.toNat * 64 :=
      psum_le _ _ _ (fun k hk => by have := hv k (by omega); omega)
    have hpbv : pb.toNat + (blkVars (H := Model env) bw i).toNat < 2 ^ 40 := by
      rw [hpb, hvi]; unfold dB; have : i.toNat * 64 ≤ 2 ^ 32 * 64 := Nat.mul_le_mul_right _ (by omega)
      omega
    have hmv : (muOf (Model env)).toNat + (blkVars (H := Model env) bw i).toNat < 2 ^ 64 := by
      rw [hmuN, hvi]; omega
    have h6 : 6 ≤ (env.w 0).toNat := hok.1
    rw [checkBlocks, dite_eq_left_of_eq_true (eq_true h)]
    by_cases hg : Ops.len (H := Model env) t < pow2 58
    · rw [WiringCSound.ite_t _ _ hg]
      have hlen58 : t.s.length < 2 ^ 58 := by
        have := UInt64.lt_iff_toNat_lt.1 hg
        rw [len_def, u_ofNat (by omega), WiringCSound.pow2_toNat _ (by decide)] at this
        exact this
      dsimp only
      rw [evalAt_focus h2 env _ _ _ _ hmv (by omega)]
      obtain ⟨tl, e1, e2, e3⟩ := WiringCEval.evalAt_weight_eq
        (env := env.fenv (muOf (Model env)) pb (blkVars (H := Model env) bw i)
          (shr (blkOff (H := Model env) bw i) (blkVars (H := Model env) bw i)))
        hw hok h2 t.s (env.w 0) (by omega) h6 (by omega)
      have hmuF : muOf (WiringCSound.Model (env.fenv (muOf (Model env)) pb (blkVars (H := Model env) bw i)
          (shr (blkOff (H := Model env) bw i) (blkVars (H := Model env) bw i)))) = muOf (Model env) :=
        (WiringCWords.muOf_eq (env := env.fenv _ _ _ _) hw hok).1.trans hmuE.symm
      rw [hmuF] at e1 e3
      rw [e1]
      have htop : (WiringC.top (H := Focus (Model env) (muOf (Model env)) pb (blkVars (H := Model env) bw i)
            (shr (blkOff (H := Model env) bw i) (blkVars (H := Model env) bw i)))
            ({ s := t.s ++ tl, d := t.d, ok := t.ok } : St F) : F)
          = (decode env.w).weightAt (rOf env (muOf (Model env)).toNat)
              (fullB env bw (env.w 0).toNat (muOf (Model env)).toNat i.toNat) := by
        refine (show _ = (WiringC.top (H := WiringCSound.Model (env.fenv (muOf (Model env)) pb
          (blkVars (H := Model env) bw i) (shr (blkOff (H := Model env) bw i) (blkVars (H := Model env) bw i))))
          (t.s ++ tl) : F) from rfl).trans ?_
        rw [e3]
        congr 1
        · exact vec_focus_r _ _ _ _ _
        · show vec (focusPoint env.ch _ _ _ _) _ _ = _
          rw [vec_focus_rho _ _ _ _ _ _ (by omega) (by rw [hvi]; exact hvi'), hvi, hpb]
          unfold fullB rhoB selB
          rw [UInt64.ofNat_toNat]
      rw [htop]
      have h4v : (4 * blkVars (H := Model env) bw i).toNat = 4 * vB env bw i.toNat := by
        rw [u_mul (by rw [hvi]; simp; omega), hvi]; rfl
      have hp4 : (p + 4 * blkVars (H := Model env) bw i).toNat = p0 + eB env bw i.toNat + 4 * vB env bw i.toNat := by
        rw [u_add (by rw [h4v, hp]; omega), h4v, hp]
      have hp41 : (p + 4 * blkVars (H := Model env) bw i + 1).toNat = p0 + eB env bw i.toNat + 4 * vB env bw i.toNat + 1 := by
        rw [u_add (by rw [hp4]; simp; omega), hp4]; rfl
      have hp42 : (p + 4 * blkVars (H := Model env) bw i + 2).toNat = p0 + eB env bw i.toNat + 4 * vB env bw i.toNat + 2 := by
        rw [u_add (by rw [hp4]; simp; omega), hp4]; rfl
      have hcl : (Ops.get t (p + 4 * blkVars (H := Model env) bw i) : Model env) = claims i.toNat := by
        rw [get_def, hp4]
        exact (hent i.toNat (Nat.le_refl _) (by omega)).1
      have hvl : (Ops.get t (p + 4 * blkVars (H := Model env) bw i + 1) : Model env) = vals i.toNat := by
        rw [get_def, hp41]
        exact (hent i.toNat (Nat.le_refl _) (by omega)).2
      rw [hcl, hvl, assertZero_def]
      dsimp only
      simp only [add_def, mul_def]
      have ih := checkBlocks_model h2 env hw hok bw nB hv hn64 hnB p0 hp0 claims vals m (i + 1)
        (p + 4 * blkVars (H := Model env) bw i + 2) (pb + blkVars (H := Model env) bw i)
        { s := t.s ++ tl, d := t.d, ok := t.ok && isZeroB (add (claims i.toNat) (mul (vals i.toNat)
          ((decode env.w).weightAt (rOf env (muOf (Model env)).toNat)
            (fullB env bw (env.w 0).toNat (muOf (Model env)).toNat i.toNat)))) }
        (by rw [hi1]; omega) (by rw [hi1]; omega)
        (by rw [hp42, hi1, hE1]; omega)
        (by rw [u_add (by omega), hpb, hvi, hi1, dB_succ])
        (by simp; omega) (by simp; omega)
        (fun j hj1 hj2 => by
          rw [hi1] at hj1
          have := hent j (by omega) hj2
          have hm2 : eB env bw (j + 1) ≤ eB env bw nB.toNat := psum_mono (fun k => 4 * vB env bw k + 2) (by omega)
          rw [eB_succ] at hm2
          simp only
          rw [getD_append_left' _ _ _ (by omega), getD_append_left' _ _ _ (by omega)]
          exact this)
      obtain ⟨⟨⟨mid, hmid⟩, hd⟩, hcheck, hcomp⟩ := ih
      refine ⟨⟨⟨tl ++ mid, by rw [hmid]; simp⟩, hd⟩, fun hok' => ?_, fun hfit hok' hcl' => ?_⟩
      · obtain ⟨hok2, hrest⟩ := hcheck hok'
        simp only [Bool.and_eq_true, isZeroB_iff] at hok2
        refine ⟨hok2.1, fun j hj1 hj2 => ?_⟩
        rcases Nat.lt_or_ge i.toNat j with hij | hij
        · exact hrest j (by rw [hi1]; omega) hj2
        · have hj : j = i.toNat := by omega
          subst hj
          rw [eq_of_add_eq_zero h2 _ _ hok2.2, LawfulCommRing.mul_comm]
      · refine hcomp hfit ?_ (fun j hj1 hj2 => hcl' j (by rw [hi1] at hj1; omega) hj2)
        simp only [Bool.and_eq_true, isZeroB_iff]
        refine ⟨hok', ?_⟩
        rw [hcl' i.toNat (Nat.le_refl _) (by omega), LawfulCommRing.mul_comm]
        exact add_self_char2 h2 _
    · rw [WiringCSound.ite_f _ _ hg, assertZero_def]
      refine ⟨⟨⟨[], by simp⟩, rfl⟩, fun hok' => ?_, fun hfit _ _ => ?_⟩
      · simp only [one_def, isZeroB_one, Bool.and_false, Bool.false_eq_true] at hok'
      · exfalso
        apply hg
        have hfit' : t.s.length < 2 ^ 58 := hfit
        apply UInt64.lt_iff_toNat_lt.2
        rw [len_def, u_ofNat (by omega), WiringCSound.pow2_toNat _ (by decide)]
        exact hfit'

end check

section run

variable {F : Type} [LawfulIntegralDomain F]

open Dsig.Verifier.WiringCDyn (evalAt_model)

theorem sumTo_front (f : Nat → F) : ∀ m, sumTo f (m + 1) = add (f 0) (sumTo (fun k => f (k + 1)) m)
  | 0 => by
    show add zero (f 0) = add (f 0) zero
    rw [LawfulCommRing.zero_add, add_zero]
  | m + 1 => by
    show add (sumTo f (m + 1)) (f (m + 1)) = add (f 0) (add (sumTo (fun k => f (k + 1)) m) (f (m + 1)))
    rw [sumTo_front f m, add_assoc]

/-- `sumFrom` adds the entries `sb + i ..` to the accumulator. -/
theorem sumFrom_model (env : Env F) (t : St F) (sb nB : UInt64) (hb : sb.toNat + nB.toNat < 2 ^ 64) :
    ∀ (m : Nat) (i : UInt64) (acc : F), nB.toNat - i.toNat = m → i.toNat ≤ nB.toNat →
      (sumFrom (H := Model env) t sb nB i acc : F)
        = add acc (sumTo (fun k => t.s.getD (sb.toNat + i.toNat + k) zero) m)
  | 0, i, acc, hm, hi => by
    have h : ¬ i < nB := fun h => by have := UInt64.lt_iff_toNat_lt.1 h; omega
    rw [sumFrom, dite_eq_right_of_eq_false (eq_false h)]
    show acc = add acc zero
    rw [add_zero]
  | m + 1, i, acc, hm, hi => by
    have h : i < nB := UInt64.lt_iff_toNat_lt.2 (by omega)
    have hi1 : (i + 1).toNat = i.toNat + 1 := toNat_succ' h
    rw [sumFrom, dite_eq_left_of_eq_true (eq_true h), sumFrom_model env t sb nB hb m (i + 1) _ (by omega) (by omega),
      sumTo_front, hi1]
    simp only [add_def, get_def]
    rw [u_add (by omega), add_assoc]
    congr 2
    apply congrArg (fun f => sumTo f m)
    funext k
    congr 1
    omega

/-- `blocksOk` bounds every block's variables from `i` on. -/
theorem blocksOk_model (env : Env F) (n bw nB : UInt64) :
    ∀ (m : Nat) (i : UInt64), nB.toNat - i.toNat = m → blocksOk (H := Model env) n bw nB i = true →
      ∀ j, i.toNat ≤ j → j < nB.toNat → vB env bw j ≤ n.toNat
  | 0, i, hm, _, j, hj1, hj2 => by omega
  | m + 1, i, hm, hb, j, hj1, hj2 => by
    have h : i < nB := UInt64.lt_iff_toNat_lt.2 (by omega)
    have hi1 : (i + 1).toNat = i.toNat + 1 := toNat_succ' h
    rw [blocksOk, dite_eq_left_of_eq_true (eq_true h)] at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases Nat.lt_or_ge i.toNat j with hij | hij
    · exact blocksOk_model env n bw nB m (i + 1) (by omega) hb.2 j (by omega) hj2
    · have hj : j = i.toNat := by omega
      subst hj
      unfold vB
      rw [UInt64.ofNat_toNat]
      exact UInt64.le_iff_toNat_le.1 hb.1

/-- **The values.** From block `i`, `pushValues` pushes the blocks' values in order. -/
theorem pushValues_model (env : Env F) (bw nB : UInt64) (p0 : Nat) (hp0 : p0 + eB env bw nB.toNat < 2 ^ 41)
    (vals : Nat → F) :
    ∀ (m : Nat) (i p : UInt64) (t : St F), nB.toNat - i.toNat = m → i.toNat ≤ nB.toNat →
      p.toNat = p0 + eB env bw i.toNat → p0 + eB env bw nB.toNat ≤ t.s.length →
      (∀ j, i.toNat ≤ j → j < nB.toNat → t.s.getD (p0 + eB env bw j + 4 * vB env bw j + 1) zero = vals j) →
      pushValues (H := Model env) bw nB i p t
        = ⟨t.s ++ (List.range m).map (fun k => vals (i.toNat + k)), t.d, t.ok⟩
  | 0, i, p, t, hm, hi, _, _, _ => by
    have h : ¬ i < nB := fun h => by have := UInt64.lt_iff_toNat_lt.1 h; omega
    rw [pushValues, dite_eq_right_of_eq_false (eq_false h)]
    simp
  | m + 1, i, p, t, hm, hi, hp, hcov, hent => by
    have h : i < nB := UInt64.lt_iff_toNat_lt.2 (by omega)
    have hi1 : (i + 1).toNat = i.toNat + 1 := toNat_succ' h
    have hvi : (blkVars (H := Model env) bw i).toNat = vB env bw i.toNat := by
      unfold vB; rw [UInt64.ofNat_toNat]
    have hmono : eB env bw (i.toNat + 1) ≤ eB env bw nB.toNat :=
      psum_mono (fun k => 4 * vB env bw k + 2) (show i.toNat + 1 ≤ nB.toNat by omega)
    have hE1 := eB_succ env bw i.toNat
    have h4v : (4 * blkVars (H := Model env) bw i).toNat = 4 * vB env bw i.toNat := by
      rw [u_mul (by rw [hvi]; simp; omega), hvi]; rfl
    have hp4 : (p + 4 * blkVars (H := Model env) bw i).toNat = p0 + eB env bw i.toNat + 4 * vB env bw i.toNat := by
      rw [u_add (by rw [h4v, hp]; omega), h4v, hp]
    have hp41 : (p + 4 * blkVars (H := Model env) bw i + 1).toNat = p0 + eB env bw i.toNat + 4 * vB env bw i.toNat + 1 := by
      rw [u_add (by rw [hp4]; simp; omega), hp4]; rfl
    have hp42 : (p + 4 * blkVars (H := Model env) bw i + 2).toNat = p0 + eB env bw i.toNat + 4 * vB env bw i.toNat + 2 := by
      rw [u_add (by rw [hp4]; simp; omega), hp4]; rfl
    rw [pushValues, dite_eq_left_of_eq_true (eq_true h)]
    dsimp only
    rw [push_def, get_def, hp41, hent i.toNat (Nat.le_refl _) (by omega)]
    rw [pushValues_model env bw nB p0 hp0 vals m (i + 1) _ _ (by omega) (by omega) (by rw [hp42, hi1, hE1]; omega) (by simp; omega)
      (fun j hj1 hj2 => by
        rw [hi1] at hj1
        have hm2 : eB env bw (j + 1) ≤ eB env bw nB.toNat := psum_mono (fun k => 4 * vB env bw k + 2) (by omega)
        rw [eB_succ] at hm2
        dsimp only
        rw [getD_append_left' _ _ _ ?_]
        · exact hent j (by omega) hj2
        · omega)]
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, List.append_assoc, List.cons_append,
      List.nil_append, Nat.add_zero, hi1, St.mk.injEq, and_true]
    congr 2
    refine List.map_congr_left (fun k _ => ?_)
    simp only [Function.comp]
    congr 1
    omega

/-- **The compiled receiver at the model.** On words the Rust side has checked (`hw`, `hok`) and
blocks `recvOk` takes, run from an empty scratch list against the prover strategy `env.P` with the
challenges `env.ch`: the run always ends its scratch list with the blocks' values, the claims it
returns; and if it accepts, then at `r`, the first `μ` challenges, the shares pass the target check
`target(r) + Σ_B s_B = 0`, and every block's compressed rounds from its share along its challenges
end at `weightAt r (ρ_B ‖ bits(sel_B)) · value_B`. Hypotheses: `Char2 F`; `hw`, `hok` (Rust's
`check_evaluable` and `validate_bounds`); `hrecv` (`receive`'s own first check); `hch` (the
challenge list holds the `μ + Σ_B v_B` challenges the run draws). The last conjunct: it draws exactly
those. -/
theorem receive_model_out (h2 : Char2 F) (env : Env F) (hw : WordsOk env.w) (hok : (decode env.w).ok)
    (bw nB : UInt64) (hrecv : recvOk (H := Model env) bw nB = true)
    (hch : dB env bw (decode env.w).mu nB.toNat ≤ env.ch.length) :
    ((∃ mid, (receive (H := Model env) (⟨[], 0, true⟩ : St F) bw nB).s
        = mid ++ (List.range nB.toNat).map (valB env bw (decode env.w).mu)) ∧
    ((receive (H := Model env) (⟨[], 0, true⟩ : St F) bw nB).ok = true →
      add ((decode env.w).target (rOf env (decode env.w).mu)) (sumTo (share env (decode env.w).mu) nB.toNat)
          = zero ∧
      ∀ j, j < nB.toNat →
        scRunC (Qb env bw (decode env.w).mu j) 2 [] (share env (decode env.w).mu j) (rhoB env bw (decode env.w).mu j)
          = mul ((decode env.w).weightAt (rOf env (decode env.w).mu)
              (fullB env bw (decode env.w).bitVars (decode env.w).mu j)) (valB env bw (decode env.w).mu j)) ∧
    ((receive (H := Model env) (⟨[], 0, true⟩ : St F) bw nB).s.length < 2 ^ 58 →
      add ((decode env.w).target (rOf env (decode env.w).mu)) (sumTo (share env (decode env.w).mu) nB.toNat)
          = zero →
      (∀ j, j < nB.toNat →
        scRunC (Qb env bw (decode env.w).mu j) 2 [] (share env (decode env.w).mu j) (rhoB env bw (decode env.w).mu j)
          = mul ((decode env.w).weightAt (rOf env (decode env.w).mu)
              (fullB env bw (decode env.w).bitVars (decode env.w).mu j)) (valB env bw (decode env.w).mu j)) →
      (receive (H := Model env) (⟨[], 0, true⟩ : St F) bw nB).ok = true)) ∧
    (receive (H := Model env) (⟨[], 0, true⟩ : St F) bw nB).d = dB env bw (decode env.w).mu nB.toNat := by
  obtain ⟨hmuE, hmu64⟩ := muOf_mu env hw hok
  have hmuN : (muOf (Model env)).toNat = (decode env.w).mu := by rw [hmuE]; exact u_ofNat (by omega)
  have hbits : (decode env.w).bitVars = (env.w 0).toNat := rfl
  rw [← hmuN, hbits]
  rw [← hmuN] at hch
  generalize hμ : (muOf (Model env)).toNat = μ at hch hmuN ⊢
  -- what `recvOk` gives
  have hr := hrecv
  simp only [recvOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨-, hn64⟩, hnB⟩, hbl⟩ := hr
  have hn64' : (env.w 0).toNat < 64 := UInt64.lt_iff_toNat_lt.1 hn64
  have hnB' : nB.toNat < 2 ^ 32 := by
    have := UInt64.lt_iff_toNat_lt.1 hnB; rw [WiringCSound.pow2_toNat _ (by decide)] at this; exact this
  have hv := blocksOk_model env (env.w 0) bw nB nB.toNat 0 (by simp) hbl
  have hv' : ∀ j, j < nB.toNat → vB env bw j ≤ (env.w 0).toNat := fun j hj => hv j (Nat.zero_le _) hj
  have hv63 : ∀ j, j < nB.toNat → vB env bw j ≤ 63 := fun j hj => by have := hv' j hj; omega
  have heB : eB env bw nB.toNat ≤ nB.toNat * 254 :=
    psum_le _ _ _ (fun k hk => by have := hv63 k hk; omega)
  have heB' : nB.toNat * 254 ≤ (2 ^ 32 - 1) * 254 := Nat.mul_le_mul_right _ (by omega)
  -- the draws and the shares
  have h1 : drawN (H := Model env) (muOf (Model env)) (⟨[], 0, true⟩ : St F) = ⟨rOf env μ, μ, true⟩ := by
    rw [drawN_model μ _ _ hμ]
    simp [rOf]
  have h2' : RecvOps.recv (H := Model env) (⟨rOf env μ, μ, true⟩ : St F) 0 nB
      = ⟨rOf env μ ++ (List.range nB.toNat).map (share env μ), μ, true⟩ := by
    rw [recv_def]; rfl
  have hl2 : (rOf env μ ++ (List.range nB.toNat).map (share env μ)).length = μ + nB.toNat := by simp [rOf]
  -- the target
  obtain ⟨tl, e1, e2, e3⟩ := WiringCEval.evalAt_target_eq (env := env.wenv) hw hok
    (rOf env μ ++ (List.range nB.toNat).map (share env μ)) 0 (by rw [hl2]; omega)
  rw [← muOf_model] at e1 e3
  have h3 : evalAt (H := Model env) true (⟨rOf env μ ++ (List.range nB.toNat).map (share env μ), μ, true⟩ : St F)
      (muOf (Model env)) 0 = ⟨rOf env μ ++ (List.range nB.toNat).map (share env μ) ++ tl, μ, true⟩ := by
    rw [evalAt_model]; dsimp only; rw [e1]
  have hrv : WiringCSound.vec env.wenv.x 0 (muOf (Model env)) = rOf env μ := by
    rw [WiringCDyn.vec_toNat_add _ _ _ (by simpa using (muOf (Model env)).toNat_lt), hμ]
    simp [rOf, Env.wenv]
  rw [hrv] at e3
  have hsb : (Ops.len (H := Model env) (⟨rOf env μ, μ, true⟩ : St F)).toNat = μ := by
    rw [len_def]; simp [rOf]; omega
  have hsum : (sumFrom (H := Model env)
      (⟨rOf env μ ++ (List.range nB.toNat).map (share env μ) ++ tl, μ, true⟩ : St F)
      (Ops.len (H := Model env) (⟨rOf env μ, μ, true⟩ : St F)) nB 0
      (WiringC.top (H := Model env) (⟨rOf env μ ++ (List.range nB.toNat).map (share env μ) ++ tl, μ, true⟩ : St F)) : F)
      = add ((decode env.w).target (rOf env μ)) (sumTo (share env μ) nB.toNat) := by
    rw [sumFrom_model env _ _ _ (by rw [hsb]; omega) nB.toNat 0 _ (by simp) (by simp)]
    have htop : (WiringC.top (H := Model env)
        (⟨rOf env μ ++ (List.range nB.toNat).map (share env μ) ++ tl, μ, true⟩ : St F) : F)
        = (decode env.w).target (rOf env μ) := e3
    rw [htop]
    congr 1
    refine sumTo_congr _ (fun k hk => ?_)
    rw [hsb, UInt64.toNat_zero, Nat.add_zero, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp [rOf]), List.getElem?_append_left (by simp [rOf]; omega)]
    simp [rOf, hk]
  -- the receiver's first part
  unfold receive
  rw [hrecv]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, rd, word_def]
  rw [h1, h2', h3, assertZero_def]
  dsimp only
  rw [hsum]
  generalize hX : add ((decode env.w).target (rOf env μ)) (sumTo (share env μ) nB.toNat) = X
  generalize hS3 : rOf env μ ++ (List.range nB.toNat).map (share env μ) ++ tl = S3
  have hL3 : S3.length = μ + nB.toNat + tl.length := by rw [← hS3]; simp [rOf]; omega
  have hp4 : (Ops.len (H := Model env) (⟨S3, μ, true && isZeroB X⟩ : St F)).toNat = S3.length := by
    rw [len_def]; show (UInt64.ofNat S3.length).toNat = _; exact u_ofNat (by omega)
  -- the blocks' rounds
  obtain ⟨r1, r2, ⟨mid5, hmid5⟩, r4, r5⟩ := recvBlocks_model h2 env bw
    (Ops.len (H := Model env) (⟨rOf env μ, μ, true⟩ : St F)) nB μ hv63 hch nB.toNat 0
    (⟨S3, μ, true && isZeroB X⟩ : St F) (by simp) (by simp) (by simp [dB, psum])
    (by simp only [UInt64.toNat_zero]; rw [hL3]; unfold eB at heB ⊢; simp [psum]; omega)
    (by rw [hsb, hL3]; omega)
    (fun j _ hj => by
      rw [hsb, ← hS3, List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp [rOf]), List.getElem?_append_left (by simp [rOf]; omega)]
      simp [rOf, hj])
  simp only [UInt64.toNat_zero] at r4 r5
  have heB0 : eB env bw 0 = 0 := rfl
  rw [heB0] at r4 r5
  generalize hR5 : recvBlocks (H := Model env) (Ops.len (H := Model env) (⟨rOf env μ, μ, true⟩ : St F)) bw nB 0
    (⟨S3, μ, true && isZeroB X⟩ : St F) = R5 at r1 r2 hmid5 r4 r5
  dsimp only at r1 r4 r5 hmid5
  -- the final checks
  have hmuP : (muOf (Model env)).toNat = dB env bw (muOf (Model env)).toNat (UInt64.toNat 0) := by
    simp [dB, psum]
  obtain ⟨⟨⟨mid6, hmid6⟩, hd6⟩, hchk⟩ := checkBlocks_model h2 env hw hok bw nB hv' hn64' hnB' S3.length
    (by rw [hL3]; omega)
    (fun j => scRunC (Qb env bw μ j) 2 [] (share env μ j) (rhoB env bw μ j)) (valB env bw μ) nB.toNat 0
    (Ops.len (H := Model env) (⟨S3, μ, true && isZeroB X⟩ : St F)) (muOf (Model env)) R5 (by simp) (by simp)
    (by rw [hp4]; rfl) hmuP (by rw [r4, hL3]; omega) (by rw [r4]; omega)
    (fun j _ hj => by
      have := r5 j (Nat.zero_le _) hj
      simp only [Nat.sub_zero] at this
      exact this)
  generalize hR6 : checkBlocks (H := Model env) (muOf (Model env)) (env.w 0) bw nB 0
    (Ops.len (H := Model env) (⟨S3, μ, true && isZeroB X⟩ : St F)) (muOf (Model env)) R5 = R6 at hmid6 hd6 hchk
  -- the values
  rw [pushValues_model env bw nB S3.length (by rw [hL3]; omega) (valB env bw μ) nB.toNat 0 _ R6 (by simp) (by simp)
    (by rw [hp4]; rfl) (by rw [hmid6, List.length_append, r4]; omega)
    (fun j _ hj => by
      rw [hmid6, getD_append_left' _ _ _ (by
        have hm2 : eB env bw (j + 1) ≤ eB env bw nB.toNat := psum_mono (fun k => 4 * vB env bw k + 2) (by omega)
        rw [eB_succ] at hm2
        rw [r4]; omega)]
      have := (r5 j (Nat.zero_le _) hj).2
      simp only [Nat.sub_zero] at this
      exact this)]
  refine ⟨⟨⟨R6.s, by simp⟩, fun hok7 => ?_, fun hfit htgt hcl' => ?_⟩, by rw [hd6, r2]⟩
  · obtain ⟨hok5, hcl⟩ := hchk.1 hok7
    rw [r1] at hok5
    simp only [Bool.true_and, isZeroB_iff] at hok5
    refine ⟨hX ▸ hok5, fun j hj => ?_⟩
    have := hcl j (Nat.zero_le _) hj
    rw [hμ] at this
    exact this
  · refine hchk.2 (by simp at hfit; omega) (by rw [r1]; simp only [Bool.true_and, isZeroB_iff]; exact hX ▸ htgt)
      (fun j _ hj => by rw [hμ]; exact hcl' j hj)

/-- `receive_model_out` without the count of draws. -/
theorem receive_model (h2 : Char2 F) (env : Env F) (hw : WordsOk env.w) (hok : (decode env.w).ok)
    (bw nB : UInt64) (hrecv : recvOk (H := Model env) bw nB = true)
    (hch : dB env bw (decode env.w).mu nB.toNat ≤ env.ch.length) :
    (∃ mid, (receive (H := Model env) (⟨[], 0, true⟩ : St F) bw nB).s
        = mid ++ (List.range nB.toNat).map (valB env bw (decode env.w).mu)) ∧
    ((receive (H := Model env) (⟨[], 0, true⟩ : St F) bw nB).ok = true →
      add ((decode env.w).target (rOf env (decode env.w).mu)) (sumTo (share env (decode env.w).mu) nB.toNat)
          = zero ∧
      ∀ j, j < nB.toNat →
        scRunC (Qb env bw (decode env.w).mu j) 2 [] (share env (decode env.w).mu j) (rhoB env bw (decode env.w).mu j)
          = mul ((decode env.w).weightAt (rOf env (decode env.w).mu)
              (fullB env bw (decode env.w).bitVars (decode env.w).mu j)) (valB env bw (decode env.w).mu j)) ∧
    ((receive (H := Model env) (⟨[], 0, true⟩ : St F) bw nB).s.length < 2 ^ 58 →
      add ((decode env.w).target (rOf env (decode env.w).mu)) (sumTo (share env (decode env.w).mu) nB.toNat)
          = zero →
      (∀ j, j < nB.toNat →
        scRunC (Qb env bw (decode env.w).mu j) 2 [] (share env (decode env.w).mu j) (rhoB env bw (decode env.w).mu j)
          = mul ((decode env.w).weightAt (rOf env (decode env.w).mu)
              (fullB env bw (decode env.w).bitVars (decode env.w).mu j)) (valB env bw (decode env.w).mu j)) →
      (receive (H := Model env) (⟨[], 0, true⟩ : St F) bw nB).ok = true) :=
  (receive_model_out h2 env hw hok bw nB hrecv hch).1

/-- **The verdict, as an equivalence**: when the run's scratch list ends below `2^58` entries, the
compiled receiver accepts exactly when the target check and every block's final check hold.
Hypotheses as `receive_model`'s, and `hfit`. -/
theorem receive_iff (h2 : Char2 F) (env : Env F) (hw : WordsOk env.w) (hok : (decode env.w).ok)
    (bw nB : UInt64) (hrecv : recvOk (H := Model env) bw nB = true)
    (hch : dB env bw (decode env.w).mu nB.toNat ≤ env.ch.length)
    (hfit : (receive (H := Model env) (⟨[], 0, true⟩ : St F) bw nB).s.length < 2 ^ 58) :
    (receive (H := Model env) (⟨[], 0, true⟩ : St F) bw nB).ok = true ↔
      (add ((decode env.w).target (rOf env (decode env.w).mu)) (sumTo (share env (decode env.w).mu) nB.toNat)
          = zero ∧
      ∀ j, j < nB.toNat →
        scRunC (Qb env bw (decode env.w).mu j) 2 [] (share env (decode env.w).mu j) (rhoB env bw (decode env.w).mu j)
          = mul ((decode env.w).weightAt (rOf env (decode env.w).mu)
              (fullB env bw (decode env.w).bitVars (decode env.w).mu j)) (valB env bw (decode env.w).mu j)) :=
  have h := receive_model h2 env hw hok bw nB hrecv hch
  ⟨h.2.1, fun hc => h.2.2 hfit hc.1 hc.2⟩

end run

#assert_std_axioms recvBlocks_model checkBlocks_model pushValues_model receive_model_out receive_model receive_iff

end Dsig.Verifier.WiringCRun
