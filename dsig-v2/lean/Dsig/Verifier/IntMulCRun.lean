import Dsig.Verifier.IntMulCDyn

/-! # The compiled multiplier receiver runs `Plan.chain`: the framework and the rounds

`Dsig.Verifier.IntMulC.receive` is one scalar definition over the operations `IntMulC.Ops`; at the
model instance `Dsig.Verifier.IntMulCSound.model` its scratch list is a list of field elements,
`recv` appends the prover's message for the challenges drawn so far, `draw` appends the next
challenge and `assertZero` conjoins a check to the verdict. `Plan.chain`
(`Dsig.Spine.IntMulSound.Compose`) is the receiver as a composition of reductions (`Red`).

`Sim ρ encA encB f` says that the compiled phase `f` runs the reduction `ρ`: from a token that
encodes the claim `a` (`encA`) and has drawn `t.d` challenges, its verdict is the old verdict and
whether `ρ` accepts on the next `ρ.N` challenges against the strategy as it stands after the
first `t.d` (`stratAt`), and when `ρ` accepts with the claim `b` the new token has drawn `ρ.N`
more and encodes `b` (`encB`). `Sim.comp` composes phases as `Red.comp` composes reductions,
`Sim.frame` carries a claim alongside, `Sim.step` is a reduction step without challenges.

The rounds: `rBlock` is what a compiled sum-check of degree `D` pushes after its claim (per round
the sent coefficients, the challenge and the next claim); its last claim is `scRunC`'s
(`rBlock_claim`), its challenges are the drawn ones (`rBlock_chal`), and `roundsSt` is the state
after `j` rounds.
-/

namespace Dsig.Verifier.IntMulCRun

open Dsig.Spine.IntMulSound Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.IntMulCSound

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-! ## Phases that run reductions -/

section Sim

variable (env : Env F)

/-- The strategy as a reduction that starts after the first `d` challenges sees it. -/
def stratAt (d : Nat) : Strat F := fun p => env.P (env.ch.take d ++ p)

/-- `f` never turns a failed evaluation into one that holds. -/
def Mono (f : Tok env → Tok env) : Prop := ∀ t : Tok env, (f t).ok = true → t.ok = true

/-- **The compiled phase `f` runs the reduction `ρ`** from the claims `encA` encodes to the
claims `encB` encodes. -/
structure Sim {A B : Type} (ρ : Red F A B) (encA : Tok env → A → Prop) (encB : Tok env → B → Prop)
    (f : Tok env → Tok env) : Prop where
  mono : Mono env f
  run : ∀ t a, encA t a → t.d + ρ.N ≤ env.ch.length →
    (f t).ok = (t.ok && (ρ.run (stratAt env t.d) a ((env.ch.drop t.d).take ρ.N)).isSome) ∧
    ∀ b, ρ.run (stratAt env t.d) a ((env.ch.drop t.d).take ρ.N) = some b →
      (f t).d = t.d + ρ.N ∧ encB (f t) b

variable {env}

theorem stratAt_append (d N : Nat) (p : List F) :
    stratAt env d ((env.ch.drop d).take N ++ p) = stratAt env (d + N) p := by
  simp only [stratAt, ← List.append_assoc, ← List.take_add]

theorem Mono.comp {f g : Tok env → Tok env} (hf : Mono env f) (hg : Mono env g) : Mono env (g ∘ f) :=
  fun t h => hf t (hg (f t) h)

/-- **Phases compose as reductions do.** -/
theorem Sim.comp {A B C : Type} {ρ₁ : Red F A B} {ρ₂ : Red F B C} {eA : Tok env → A → Prop}
    {eB : Tok env → B → Prop} {eC : Tok env → C → Prop} {f₁ f₂ : Tok env → Tok env}
    (h₁ : Sim env ρ₁ eA eB f₁) (h₂ : Sim env ρ₂ eB eC f₂) : Sim env (ρ₁.comp ρ₂) eA eC (f₂ ∘ f₁) where
  mono := h₁.mono.comp h₂.mono
  run t a ha hN := by
    have hN' : t.d + ρ₁.N + ρ₂.N ≤ env.ch.length := by rw [Red.comp_N] at hN; omega
    have e1 : ((env.ch.drop t.d).take (ρ₁.comp ρ₂).N).take ρ₁.N = (env.ch.drop t.d).take ρ₁.N := by
      rw [Red.comp_N, List.take_take]; congr 1; omega
    have e2 : ((env.ch.drop t.d).take (ρ₁.comp ρ₂).N).drop ρ₁.N = (env.ch.drop (t.d + ρ₁.N)).take ρ₂.N := by
      rw [Red.comp_N, List.drop_take, List.drop_drop]; congr 1; omega
    obtain ⟨hok₁, hb₁⟩ := h₁.run t a ha (by omega)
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
      show (f₂ (f₁ t)).ok = _
      cases h : (f₂ (f₁ t)).ok
      · simp
      · have := h₂.mono _ h; rw [hok₁] at this; cases this
    | some b =>
      obtain ⟨hd, he⟩ := hb₁ b hr
      rw [hr] at hok₁
      simp only [Option.isSome_some, Bool.and_true] at hok₁
      obtain ⟨hok₂, hc₂⟩ := h₂.run (f₁ t) b he (by rw [hd]; omega)
      rw [hd] at hok₂ hc₂
      refine ⟨?_, fun c hc => ?_⟩
      · show (f₂ (f₁ t)).ok = _
        rw [hok₂, hok₁]
      · obtain ⟨hd₂, he₂⟩ := hc₂ c hc
        refine ⟨?_, he₂⟩
        show (f₂ (f₁ t)).d = _
        rw [hd₂, Red.comp_N, Nat.add_assoc]

end Sim

/-! ## The operations at the model -/

section ModelOps

variable {env : Env F}

@[simp] theorem recv_def (t : Tok env) (tag k : UInt64) :
    IntMulC.Ops.recv (H := Model env) t tag k =
      ({ s := t.s ++ (List.range k.toNat).map (fun i => (env.P (env.ch.take t.d) tag.toNat).getD i zero),
         d := t.d, ok := t.ok } : St F) := rfl

@[simp] theorem draw_def (t : Tok env) :
    IntMulC.Ops.draw (H := Model env) t = ({ s := t.s ++ [env.ch.getD t.d zero], d := t.d + 1, ok := t.ok } : St F) := rfl

@[simp] theorem assertZero_def (t : Tok env) (h : Model env) :
    IntMulC.Ops.assertZero t h
      = ({ s := t.s, d := t.d, ok := t.ok && @decide ((h : F) = zero) (Classical.propDecidable _) } : St F) := rfl

/-- A loop whose `j`-th step takes `I j` to `I (j + 1)` ends in `I n`. -/
theorem loop_inv {α : Type} (n : Nat) (f : α → UInt64 → α) (I : Nat → α) (hn : n < 2 ^ 64)
    (hs : ∀ j, j < n → f (I j) (UInt64.ofNat j) = I (j + 1)) : IntMulC.loop (UInt64.ofNat n) f 0 (I 0) = I n := by
  rw [loop_eq, u_ofNat hn]
  suffices h : ∀ j, j ≤ n → (List.range j).foldl (fun a k => f a (UInt64.ofNat k)) (I 0) = I j from h n (Nat.le_refl n)
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih => rw [List.range_succ, List.foldl_append, ih (by omega)]; exact hs j (by omega)

/-- Entry `L - k` read through a token of length `L`. -/
theorem get_back (t : Tok env) (k : Nat) (hk : k ≤ t.s.length) (hl : t.s.length < 2 ^ 64) :
    (IntMulC.Ops.get t (IntMulC.Ops.len (H := Model env) t - UInt64.ofNat k) : Model env)
      = t.s.getD (t.s.length - k) zero := by
  rw [get_def, len_def, u_sub (by rw [u_ofNat hl, u_ofNat (by omega)]; exact hk), u_ofNat hl, u_ofNat (by omega)]

end ModelOps

/-! ## Sum-check rounds -/

section Rounds

/-- What a compiled sum-check of degree `D` pushes after its claim, against the messages `Q` and
the challenges `rs` from the prefix `pref` and the claim `c`: per round the message's first `D`
entries, the challenge and the next claim (`scRunC`'s step). -/
def rBlock (Q : List F → List F) (D : Nat) : List F → F → List F → List F
  | _, _, [] => []
  | pref, c, r :: rs =>
    (List.range D).map (fun i => (Q pref).getD i zero) ++
      [r, UniPoly.eval ⟨roundCoeffs D c (Q pref)⟩ r] ++
      rBlock Q D (pref ++ [r]) (UniPoly.eval ⟨roundCoeffs D c (Q pref)⟩ r) rs

theorem rBlock_length (Q : List F → List F) (D : Nat) :
    ∀ (rs pref : List F) (c : F), (rBlock Q D pref c rs).length = (D + 2) * rs.length
  | [], _, _ => rfl
  | r :: rs, pref, c => by
    simp only [rBlock, List.length_append, List.length_map, List.length_range, List.length_cons,
      List.length_nil, rBlock_length Q D rs]
    rw [Nat.mul_succ]; omega

theorem rBlock_snoc (Q : List F → List F) (D : Nat) (r : F) :
    ∀ (rs pref : List F) (c : F), rBlock Q D pref c (rs ++ [r]) = rBlock Q D pref c rs ++
      ((List.range D).map (fun i => (Q (pref ++ rs)).getD i zero) ++
        [r, UniPoly.eval ⟨roundCoeffs D (scRunC Q D pref c rs) (Q (pref ++ rs))⟩ r])
  | [], pref, c => by simp [rBlock, scRunC]
  | a :: rs, pref, c => by
    simp only [List.cons_append, rBlock, scRunC]
    rw [rBlock_snoc Q D r rs (pref ++ [a])]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- The claim after the rounds `rs` sits `(D + 2) |rs|` entries after the first claim. -/
theorem rBlock_claim (Q : List F → List F) (D : Nat) :
    ∀ (rs pref : List F) (c : F), (c :: rBlock Q D pref c rs).getD ((D + 2) * rs.length) zero
      = scRunC Q D pref c rs
  | [], _, _ => by simp [scRunC]
  | r :: rs, pref, c => by
    simp only [rBlock, scRunC, List.length_cons]
    rw [show (D + 2) * (rs.length + 1) = (D + 2) + (D + 2) * rs.length by rw [Nat.mul_succ]; omega,
      ← rBlock_claim Q D rs (pref ++ [r])]
    have hp : (c :: ((List.range D).map (fun i => (Q pref).getD i zero) ++ [r])).length = D + 2 := by simp
    have e : c :: ((List.range D).map (fun i => (Q pref).getD i zero) ++
        [r, UniPoly.eval ⟨roundCoeffs D c (Q pref)⟩ r] ++
        rBlock Q D (pref ++ [r]) (UniPoly.eval ⟨roundCoeffs D c (Q pref)⟩ r) rs) =
        (c :: ((List.range D).map (fun i => (Q pref).getD i zero) ++ [r])) ++
          (UniPoly.eval ⟨roundCoeffs D c (Q pref)⟩ r ::
            rBlock Q D (pref ++ [r]) (UniPoly.eval ⟨roundCoeffs D c (Q pref)⟩ r) rs) := by simp
    rw [e, ← hp, getD_mid]

/-- Round `j`'s challenge sits at `(D + 2) j + D + 1`. -/
theorem rBlock_chal (Q : List F → List F) (D : Nat) :
    ∀ (rs pref : List F) (c : F) (j : Nat), j < rs.length →
      (c :: rBlock Q D pref c rs).getD ((D + 2) * j + D + 1) zero = rs.getD j zero
  | [], _, _, j, h => absurd h (Nat.not_lt_zero _)
  | r :: rs, pref, c, j, h => by
    have e : c :: rBlock Q D pref c (r :: rs) =
        (c :: (List.range D).map (fun i => (Q pref).getD i zero)) ++
          (r :: UniPoly.eval ⟨roundCoeffs D c (Q pref)⟩ r ::
            rBlock Q D (pref ++ [r]) (UniPoly.eval ⟨roundCoeffs D c (Q pref)⟩ r) rs) := by
      simp [rBlock]
    have hp : (c :: (List.range D).map (fun i => (Q pref).getD i zero)).length = D + 1 := by simp
    rcases j with _ | j
    · rw [e, show (D + 2) * 0 + D + 1 = (c :: (List.range D).map (fun i => (Q pref).getD i zero)).length + 0 by
        rw [hp]; omega, getD_mid]
      rfl
    · have ih := rBlock_chal Q D rs (pref ++ [r]) (UniPoly.eval ⟨roundCoeffs D c (Q pref)⟩ r) j
        (by simp at h; omega)
      rw [e, show (D + 2) * (j + 1) + D + 1 =
          (c :: (List.range D).map (fun i => (Q pref).getD i zero)).length + (1 + ((D + 2) * j + D + 1)) by
        rw [hp, Nat.mul_succ]; omega, getD_mid]
      simp only [List.getD_eq_getElem?_getD] at ih ⊢
      rw [show 1 + ((D + 2) * j + D + 1) = ((D + 2) * j + D + 1) + 1 by omega, List.getElem?_cons_succ, ih]
      rfl

/-- A round polynomial reads the message's first `D` entries only. -/
theorem roundCoeffs_take (D : Nat) (c : F) (m : List F) :
    roundCoeffs (D + 1) c ((List.range (D + 1)).map fun i => m.getD i zero) = roundCoeffs (D + 1) c m := by
  have hl : ((List.range (D + 1 - 1)).map fun i => ((List.range (D + 1)).map fun i => m.getD i zero).getD (i + 1) zero)
      = (List.range (D + 1 - 1)).map fun i => m.getD (i + 1) zero := by
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    simp [List.getD_eq_getElem?_getD, show i + 1 < D + 1 by omega]
  have h0 : ((List.range (D + 1)).map fun i => m.getD i zero).getD 0 zero = m.getD 0 zero := by
    simp [List.getD_eq_getElem?_getD]
  unfold roundCoeffs
  rw [h0, hl]

end Rounds

section RoundsRun

variable {env : Env F}

theorem take_ch (t : Tok env) (N j : Nat) (hj : j ≤ N) :
    env.ch.take (t.d + j) = env.ch.take t.d ++ ((env.ch.drop t.d).take N).take j := by
  rw [List.take_take, Nat.min_eq_left hj, List.take_add]

theorem getD_ch (t : Tok env) (N j : Nat) (hj : j < N) :
    env.ch.getD (t.d + j) zero = ((env.ch.drop t.d).take N).getD j zero := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ite_true, List.getElem?_drop]

theorem take_succ_getD (l : List F) (j : Nat) (hj : j < l.length) :
    l.take (j + 1) = l.take j ++ [l.getD j zero] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- The state after `j` rounds of a compiled sum-check of degree `D`. -/
def roundsSt (t : Tok env) (c : F) (D N : Nat) (tag : UInt64) (j : Nat) : Tok env :=
  ({ s := t.s ++ c :: rBlock (fun p => stratAt env t.d p tag.toNat) D [] c (((env.ch.drop t.d).take N).take j),
     d := t.d + j, ok := t.ok } : St F)

theorem roundsSt_len (t : Tok env) (c : F) (D N : Nat) (tag : UInt64) (j : Nat) (hj : j ≤ N)
    (hN : t.d + N ≤ env.ch.length) :
    (roundsSt t c D N tag j).s.length = t.s.length + 1 + (D + 2) * j := by
  simp only [roundsSt, List.length_append, List.length_cons, rBlock_length, List.length_take,
    List.length_drop]
  rw [Nat.min_eq_left (by omega : j ≤ min N (env.ch.length - t.d))]; omega

end RoundsRun

end Dsig.Verifier.IntMulCRun
