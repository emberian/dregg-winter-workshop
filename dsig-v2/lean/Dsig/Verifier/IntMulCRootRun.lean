import Dsig.Verifier.IntMulCBatchRun
import Dsig.Verifier.IntMulCWords

/-! # The compiled receiver's first phase runs the root and the first batch

`RunsAt ρ t a t' enc`: the token `t'` is what the receiver leaves from `t` when it runs the
reduction `ρ` on the claim `a`: its verdict is `t`'s conjoined with whether `ρ` accepts on the
next `ρ.N` challenges against the strategy after the first `t.d`, and when `ρ` accepts with the
claim `b` it has drawn `ρ.N` more and `enc t' b` holds. This is `Sim` at one token
(`Sim.runsAt`), with the output's encoding free to name positions of the tokens before it, which
the receiver's later phases read. `RunsAt.comp` composes as `Red.comp` does.

* `draws_eq`: `n` compiled draws push the next `n` challenges.
* `root_runs`: from a token with room below `cap`, the compiled root (the row point `r0`, the
  sent `y0_g`) runs `rootRed`, ending at the start of the first batch (`encStart`).
* `phase1_runs`: with the compiled first batch, the receiver's first phase runs
  `(rootRed tree0 G).comp (batchTreeRed tree0 10 11 0 D0)` of the decoded plan, ending in the
  first batch's state at its depth (`encBT`) below `cap`.
-/

namespace Dsig.Verifier.IntMulCRootRun

open Dsig.Spine.IntMulSound Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.IntMulCSound Dsig.Verifier.IntMulCRun Dsig.Verifier.IntMulCTreeRun
open Dsig.Verifier.IntMulCBatchRun Dsig.Verifier.IntMulCWords Dsig.Verifier.IntMulCDyn

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] {env : Env F}

/-! ## Runs at one token -/

/-- **From `t` on the claim `a`, the receiver leaves `t'` and runs `ρ`.** -/
structure RunsAt {A B : Type} (ρ : Red F A B) (t : Tok env) (a : A) (t' : Tok env)
    (encB : Tok env → B → Prop) : Prop where
  mono : t'.ok = true → t.ok = true
  run : t.d + ρ.N ≤ env.ch.length →
    t'.ok = (t.ok && (ρ.run (stratAt env t.d) a ((env.ch.drop t.d).take ρ.N)).isSome) ∧
    ∀ b, ρ.run (stratAt env t.d) a ((env.ch.drop t.d).take ρ.N) = some b → t'.d = t.d + ρ.N ∧ encB t' b

theorem Sim.runsAt {A B : Type} {ρ : Red F A B} {encA : Tok env → A → Prop} {encB : Tok env → B → Prop}
    {f : Tok env → Tok env} (h : Sim env ρ encA encB f) {t : Tok env} {a : A} (ha : encA t a) :
    RunsAt ρ t a (f t) encB :=
  ⟨h.mono t, h.run t a ha⟩

/-- **Runs compose as reductions do.** The second run may depend on the token the first ends in. -/
theorem RunsAt.comp {A B C : Type} {ρ₁ : Red F A B} {ρ₂ : Red F B C} {t t₁ t₂ : Tok env} {a : A}
    {eB : Tok env → B → Prop} {eC : Tok env → C → Prop}
    (h₁ : RunsAt ρ₁ t a t₁ eB) (h₂ : ∀ b, eB t₁ b → RunsAt ρ₂ t₁ b t₂ eC)
    (hm : t₂.ok = true → t₁.ok = true) : RunsAt (ρ₁.comp ρ₂) t a t₂ eC where
  mono h := h₁.mono (hm h)
  run hN := by
    have hN' : t.d + ρ₁.N + ρ₂.N ≤ env.ch.length := by rw [Red.comp_N] at hN; omega
    have e1 : ((env.ch.drop t.d).take (ρ₁.comp ρ₂).N).take ρ₁.N = (env.ch.drop t.d).take ρ₁.N := by
      rw [Red.comp_N, List.take_take]; congr 1; omega
    have e2 : ((env.ch.drop t.d).take (ρ₁.comp ρ₂).N).drop ρ₁.N = (env.ch.drop (t.d + ρ₁.N)).take ρ₂.N := by
      rw [Red.comp_N, List.drop_take, List.drop_drop]; congr 1; omega
    obtain ⟨hok₁, hb₁⟩ := h₁.run (by omega)
    have hrun : (ρ₁.comp ρ₂).run (stratAt env t.d) a ((env.ch.drop t.d).take (ρ₁.comp ρ₂).N) =
        match ρ₁.run (stratAt env t.d) a ((env.ch.drop t.d).take ρ₁.N) with
        | none => none
        | some b => ρ₂.run (stratAt env (t.d + ρ₁.N)) b ((env.ch.drop (t.d + ρ₁.N)).take ρ₂.N) := by
      show (match ρ₁.run _ a _ with | none => none | some b => ρ₂.run _ b _) = _
      rw [e1, e2]
      simp only [stratAt_append]
    rw [hrun]
    cases hr : ρ₁.run (stratAt env t.d) a ((env.ch.drop t.d).take ρ₁.N) with
    | none =>
      rw [hr] at hok₁
      simp only [Option.isSome_none, Bool.and_false] at hok₁
      refine ⟨?_, fun b hb => by cases hb⟩
      cases h : t₂.ok
      · simp
      · have := hm h; rw [hok₁] at this; cases this
    | some b =>
      obtain ⟨hd, he⟩ := hb₁ b hr
      rw [hr] at hok₁
      simp only [Option.isSome_some, Bool.and_true] at hok₁
      obtain ⟨hok₂, hc₂⟩ := (h₂ b he).run (by rw [hd]; omega)
      rw [hd] at hok₂ hc₂
      refine ⟨by rw [hok₂, hok₁], fun c hc => ?_⟩
      obtain ⟨hd₂, he₂⟩ := hc₂ c hc
      exact ⟨by rw [hd₂, Red.comp_N, Nat.add_assoc], he₂⟩

/-! ## The root -/

theorem drop_getD (l : List F) (d j : Nat) : (l.drop d).getD j zero = l.getD (d + j) zero := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- **`n` compiled draws** push the next `n` challenges. -/
theorem draws_eq (t : Tok env) (n : Nat) (hn : n < 2 ^ 64) (hN : t.d + n ≤ env.ch.length) :
    IntMulC.loop (UInt64.ofNat n) (fun (t' : Tok env) (_ : UInt64) => IntMulC.Ops.draw (H := Model env) t') 0 t
      = ({ s := t.s ++ (env.ch.drop t.d).take n, d := t.d + n, ok := t.ok } : St F) := by
  have h := loop_inv (α := Tok env) n (fun t' _ => IntMulC.Ops.draw (H := Model env) t')
    (fun j => ({ s := t.s ++ (env.ch.drop t.d).take j, d := t.d + j, ok := t.ok } : St F)) hn (fun j hj => by
      simp only [draw_def]
      rw [take_succ_getD _ j (by simp only [List.length_drop]; omega), drop_getD, List.append_assoc]
      rfl)
  simp only [List.take_zero, List.append_nil, Nat.add_zero] at h
  exact h

theorem draws_ok (t : Tok env) (n : UInt64) :
    (IntMulC.loop n (fun (t' : Tok env) (_ : UInt64) => IntMulC.Ops.draw (H := Model env) t') 0 t).ok = t.ok :=
  loop_ok_eq n (fun (t' : Tok env) (_ : UInt64) => IntMulC.Ops.draw (H := Model env) t') St.ok (fun _ _ => rfl) 0 t

/-- The compiled root: the row point and the sent roots. -/
noncomputable def rootFn (t : Tok env) : Tok env :=
  IntMulC.Ops.recv (H := Model env)
    (IntMulC.loop (IntMulC.nOf (Model env)) (fun (t' : Tok env) (_ : UInt64) => IntMulC.Ops.draw (H := Model env) t') 0 t)
    0 (IntMulC.gOf (Model env))

theorem rootFn_ok (t : Tok env) : (rootFn t).ok = t.ok := by
  unfold rootFn; simp only [recv_def]; exact draws_ok t _

/-- **The compiled root runs `rootRed`**, ending at the start of the first batch: the point `r0`
at `t`'s length, tree `k`'s claim `y0_(k/2)` after it. -/
theorem root_runs (hW : WordsOk env.w) (Tr : Trees F) (hTn : Tr.n = (decode env.w).n) (t : Tok env) (cap D : Nat)
    (hcap : t.s.length + (decode env.w).n + (decode env.w).G + (decode env.w).n + 2 * (decode env.w).G
      + 2 * (decode env.w).G * ((decode env.w).n + D) + D * growth (decode env.w).n (2 * (decode env.w).G) D < cap) :
    RunsAt (rootRed Tr (decode env.w).G) t () (rootFn t)
      (encStart cap (decode env.w).n (2 * (decode env.w).G) D t.s.length (t.s.length + (decode env.w).n) 2) where
  mono h := by rwa [rootFn_ok] at h
  run hN := by
    have hrN : (rootRed Tr (decode env.w).G).N = (decode env.w).n := by
      simp only [rootRed, Red.comp_N, vzeroRed, Red.step, hTn, Nat.add_zero]
    rw [hrN] at hN ⊢
    generalize hn : (decode env.w).n = n at hN hcap hTn ⊢
    generalize hG : (decode env.w).G = G at hcap ⊢
    have hn40 : n ≤ 40 := hn ▸ n_le hW
    have hG10 : G < 2 ^ 10 := hG ▸ G_lt hW
    generalize hrs : (env.ch.drop t.d).take n = rs
    have hrsl : rs.length = n := by rw [← hrs]; simp only [List.length_take, List.length_drop]; omega
    have hrun : (rootRed Tr G).run (stratAt env t.d) () rs = some (rootState rs (env.P (env.ch.take (t.d + n)) 0)) := by
      show (match some ((), rs.take (Tr.n + 0)) with
        | none => none
        | some b => some (rootState b.2 (stratAt env t.d (rs.take (Tr.n + 0) ++ []) 0))) = _
      rw [hTn, Nat.add_zero, List.take_of_length_le (by omega), List.append_nil]
      simp only [stratAt, ← hrs, ← List.take_add]
    rw [hrun]
    have hf : rootFn t = (St.mk (t.s ++ rs ++ (List.range G).map (fun i => (env.P (env.ch.take (t.d + n)) 0).getD i zero))
        (t.d + n) t.ok : St F) := by
      unfold rootFn
      rw [nOf_eq, hn, draws_eq t n (by omega) hN, hrs, gOf_eq, hG]
      simp only [recv_def, u_ofNat (show G < 2 ^ 64 by omega)]
      rfl
    refine ⟨by rw [rootFn_ok]; simp, fun b hb => ?_⟩
    cases hb
    rw [hf]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, hrsl]; omega
    · intro k hk; simp only [List.length_append, List.length_map, List.length_range, hrsl]; omega
    · simp only [List.length_append, List.length_map, List.length_range, hrsl]; omega
    · show rs = _
      rw [List.append_assoc, show t.s.length = t.s.length + 0 from rfl, vec_mid, ← hrsl, vec_left _ _ _ _ (by omega),
        vec_self]
    · intro k hk
      show (env.P (env.ch.take (t.d + n)) 0).getD (k / 2) zero = _
      rw [show t.s.length + n + k / 2 = (t.s ++ rs).length + k / 2 by simp [hrsl], getD_mid,
        getD_range_map _ _ _ (by omega)]

theorem draws_len (t : Tok env) (n : Nat) (hn : n < 2 ^ 64) :
    (IntMulC.loop (UInt64.ofNat n) (fun (t' : Tok env) (_ : UInt64) => IntMulC.Ops.draw (H := Model env) t') 0 t).s.length
      = t.s.length + n := by
  have h := loop_inv (α := Tok env) n (fun t' _ => IntMulC.Ops.draw (H := Model env) t')
    (fun j => ({ s := t.s ++ (List.range j).map (fun i => env.ch.getD (t.d + i) zero), d := t.d + j, ok := t.ok } : St F))
    hn (fun j hj => by simp only [draw_def, List.range_succ, List.map_append, List.append_assoc]; rfl)
  simp only [List.range_zero, List.map_nil, List.append_nil, Nat.add_zero] at h
  rw [h]; simp

/-- The receiver's first phase: the root and the first batch. -/
noncomputable def phase1Fn (t : Tok env) : Tok env :=
  IntMulC.batch (H := Model env) (rootFn t) false (IntMulC.Ops.len (H := Model env) t)
    (IntMulC.Ops.len (H := Model env)
      (IntMulC.loop (IntMulC.nOf (Model env)) (fun (t' : Tok env) (_ : UInt64) => IntMulC.Ops.draw (H := Model env) t') 0 t))
    2

/-- **The receiver's first phase runs the root and the first batched tree reduction** of the
decoded plan, ending in the first batch's state at its depth below `cap`. -/
theorem phase1_runs (hW : WordsOk env.w) (seg : Nat → BitVec 64) (gen : F) (t : Tok env) (cap : Nat)
    (hcap40 : cap ≤ 2 ^ 40)
    (hcap : t.s.length + (decode env.w).n + (decode env.w).G + (decode env.w).n + 2 * (decode env.w).G
      + 2 * (decode env.w).G * ((decode env.w).n + (decode env.w).D0)
      + (decode env.w).D0 * growth (decode env.w).n (2 * (decode env.w).G) (decode env.w).D0 < cap) :
    RunsAt ((rootRed ((decode env.w).tree0 seg gen) (decode env.w).G).comp
        (batchTreeRed ((decode env.w).tree0 seg gen) 10 11 0 (decode env.w).D0)) t () (phase1Fn t)
      (encBT cap (decode env.w).d0 (decode env.w).n (2 * (decode env.w).G) (decode env.w).D0 (decode env.w).D0) := by
  have hn40 := n_le hW
  have hG10 := G_lt hW
  have hD0 := D0_le hW
  have hB := batch_sim cap hcap40 ((decode env.w).tree0 seg gen) false (decode env.w).n (2 * (decode env.w).G)
    (decode env.w).D0 10 11 t.s.length (t.s.length + (decode env.w).n) 2 rfl rfl
    (fun k hk => by rw [depthOf_false hW k hk, u_ofNat (by have := d0_le hW k hk; omega)]; rfl)
    (fun k hk => by show 1 ≤ (decode env.w).d0 k; unfold Plan.d0; split <;> exact depth_pos _)
    (by omega) (by omega) (by omega) nOf_eq (treesOf_false hW) (dMax_false hW) rfl rfl
  have hfn : phase1Fn t = (fun t' => IntMulC.batch (H := Model env) t' false (UInt64.ofNat t.s.length)
      (UInt64.ofNat (t.s.length + (decode env.w).n)) (UInt64.ofNat 2)) (rootFn t) := by
    unfold phase1Fn
    rw [nOf_eq, len_def, len_def, draws_len t _ (by omega)]
    rfl
  rw [hfn]
  exact RunsAt.comp (root_runs hW _ rfl t cap _ hcap) (fun b hb => Sim.runsAt hB hb) (hB.mono _)

end Dsig.Verifier.IntMulCRootRun
