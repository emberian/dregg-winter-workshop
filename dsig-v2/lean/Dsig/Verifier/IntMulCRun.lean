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
after `j` rounds. `cubicRounds_eq` and `quadRounds_eq`: the compiled rounds of degree three and
two from a claim leave `roundsSt` after all of them, on the next challenges against the strategy
after the first `t.d`; `pointOf_rounds`: `pointOf` then pushes those challenges.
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

/-- **A compiled cubic sum-check** of `N` rounds of message `tag` from the claim `c` pushes the
claim and `rBlock` of degree three on the next `N` challenges. -/
theorem cubicRounds_eq (t : Tok env) (c : F) (N : Nat) (tag : UInt64) (hN : t.d + N ≤ env.ch.length)
    (hl : t.s.length + 5 * N + 6 < 2 ^ 64) :
    IntMulC.cubicRounds (H := Model env) t c (UInt64.ofNat N) tag = roundsSt t c 3 N tag N := by
  unfold IntMulC.cubicRounds
  have h0 : IntMulC.Ops.push (H := Model env) t c = roundsSt t c 3 N tag 0 := by
    simp [roundsSt, rBlock]
  rw [h0]
  apply loop_inv N _ _ (by omega)
  intro j hj
  have hlen := roundsSt_len t c 3 N tag j (by omega) hN
  have hrsl : (((env.ch.drop t.d).take N).take j).length = j := by
    simp only [List.length_take, List.length_drop]; omega
  -- the claim on top
  have htop : (IntMulC.top (H := Model env) (roundsSt t c 3 N tag j) : F)
      = scRunC (fun p => stratAt env t.d p tag.toNat) 3 [] c (((env.ch.drop t.d).take N).take j) := by
    unfold IntMulC.top
    rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, get_back _ 1 (by omega) (by omega), hlen]
    rw [show t.s.length + 1 + (3 + 2) * j - 1 = t.s.length + (3 + 2) * (((env.ch.drop t.d).take N).take j).length by
      rw [hrsl]; omega]
    simp only [roundsSt]
    rw [getD_mid, rBlock_claim]
  simp only []
  rw [htop]
  generalize hrs : (env.ch.drop t.d).take N = rs at hrsl htop
  have hQ : stratAt env t.d ([] ++ rs.take j) tag.toNat = env.P (env.ch.take (t.d + j)) tag.toNat := by
    rw [take_ch t N j (Nat.le_of_lt hj), hrs]; rfl
  have hr : env.ch.getD (t.d + j) zero = rs.getD j zero := by rw [getD_ch t N j hj, hrs]
  have hrl : j < rs.length := by rw [← hrs]; simp only [List.length_take, List.length_drop]; omega
  have hT : IntMulC.Ops.draw (Model env) (IntMulC.Ops.recv (Model env) (roundsSt t c 3 N tag j) tag 3)
      = ({ s := (roundsSt t c 3 N tag j).s ++ ((List.range 3).map
            (fun i => (env.P (env.ch.take (t.d + j)) tag.toNat).getD i zero) ++ [rs.getD j zero]),
           d := t.d + j + 1, ok := t.ok } : St F) := by
    simp only [recv_def, draw_def, List.append_assoc, roundsSt, ← hr]
    rfl
  rw [hT]
  have hL : (roundsSt t c 3 N tag j).s.length < 2 ^ 64 := by omega
  simp only [show (4 : UInt64) = UInt64.ofNat 4 from rfl, show (3 : UInt64) = UInt64.ofNat 3 from rfl,
    show (2 : UInt64) = UInt64.ofNat 2 from rfl, show (1 : UInt64) = UInt64.ofNat 1 from rfl]
  rw [get_back _ 4 (by simp) (by simp; omega), get_back _ 3 (by simp) (by simp; omega),
    get_back _ 2 (by simp) (by simp; omega), get_back _ 1 (by simp) (by simp; omega)]
  simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
  rw [show (roundsSt t c 3 N tag j).s.length + (3 + 1) - 4 = (roundsSt t c 3 N tag j).s.length + 0 by omega,
    show (roundsSt t c 3 N tag j).s.length + (3 + 1) - 3 = (roundsSt t c 3 N tag j).s.length + 1 by omega,
    show (roundsSt t c 3 N tag j).s.length + (3 + 1) - 2 = (roundsSt t c 3 N tag j).s.length + 2 by omega,
    show (roundsSt t c 3 N tag j).s.length + (3 + 1) - 1 = (roundsSt t c 3 N tag j).s.length + 3 by omega,
    getD_mid, getD_mid, getD_mid, getD_mid]
  rw [IntMulCDyn.cubicNext_eq]
  simp only [push_def, roundsSt]
  rw [← hrs] at hrl ⊢
  rw [take_succ_getD _ j hrl, rBlock_snoc, hrs, hQ]
  simp [List.getD_eq_getElem?_getD, List.range_succ, Nat.add_assoc]
  have h := roundCoeffs_take (F := F) 2 (scRunC (fun p => stratAt env t.d p tag.toNat) 3 [] c (List.take j rs))
    (env.P (List.take (t.d + j) env.ch) tag.toNat)
  simp [List.getD_eq_getElem?_getD, List.range_succ] at h
  rw [h]

/-- **A compiled quadratic sum-check** of `N` rounds of message `tag` from the claim `c` pushes
the claim and `rBlock` of degree two on the next `N` challenges. -/
theorem quadRounds_eq (t : Tok env) (c : F) (N : Nat) (tag : UInt64) (hN : t.d + N ≤ env.ch.length)
    (hl : t.s.length + 4 * N + 6 < 2 ^ 64) :
    IntMulC.quadRounds (H := Model env) t c (UInt64.ofNat N) tag = roundsSt t c 2 N tag N := by
  unfold IntMulC.quadRounds
  have h0 : IntMulC.Ops.push (H := Model env) t c = roundsSt t c 2 N tag 0 := by
    simp [roundsSt, rBlock]
  rw [h0]
  apply loop_inv N _ _ (by omega)
  intro j hj
  have hlen := roundsSt_len t c 2 N tag j (by omega) hN
  have hrsl : (((env.ch.drop t.d).take N).take j).length = j := by
    simp only [List.length_take, List.length_drop]; omega
  -- the claim on top
  have htop : (IntMulC.top (H := Model env) (roundsSt t c 2 N tag j) : F)
      = scRunC (fun p => stratAt env t.d p tag.toNat) 2 [] c (((env.ch.drop t.d).take N).take j) := by
    unfold IntMulC.top
    rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, get_back _ 1 (by omega) (by omega), hlen]
    rw [show t.s.length + 1 + (2 + 2) * j - 1 = t.s.length + (2 + 2) * (((env.ch.drop t.d).take N).take j).length by
      rw [hrsl]; omega]
    simp only [roundsSt]
    rw [getD_mid, rBlock_claim]
  simp only []
  rw [htop]
  generalize hrs : (env.ch.drop t.d).take N = rs at hrsl htop
  have hQ : stratAt env t.d ([] ++ rs.take j) tag.toNat = env.P (env.ch.take (t.d + j)) tag.toNat := by
    rw [take_ch t N j (Nat.le_of_lt hj), hrs]; rfl
  have hr : env.ch.getD (t.d + j) zero = rs.getD j zero := by rw [getD_ch t N j hj, hrs]
  have hrl : j < rs.length := by rw [← hrs]; simp only [List.length_take, List.length_drop]; omega
  have hT : IntMulC.Ops.draw (Model env) (IntMulC.Ops.recv (Model env) (roundsSt t c 2 N tag j) tag 2)
      = ({ s := (roundsSt t c 2 N tag j).s ++ ((List.range 2).map
            (fun i => (env.P (env.ch.take (t.d + j)) tag.toNat).getD i zero) ++ [rs.getD j zero]),
           d := t.d + j + 1, ok := t.ok } : St F) := by
    simp only [recv_def, draw_def, List.append_assoc, roundsSt, ← hr]
    rfl
  rw [hT]
  have hL : (roundsSt t c 2 N tag j).s.length < 2 ^ 64 := by omega
  simp only [show (3 : UInt64) = UInt64.ofNat 3 from rfl,
    show (2 : UInt64) = UInt64.ofNat 2 from rfl, show (1 : UInt64) = UInt64.ofNat 1 from rfl]
  rw [get_back _ 3 (by simp) (by simp; omega),
    get_back _ 2 (by simp) (by simp; omega), get_back _ 1 (by simp) (by simp; omega)]
  simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
  rw [show (roundsSt t c 2 N tag j).s.length + (2 + 1) - 3 = (roundsSt t c 2 N tag j).s.length + 0 by omega,
    show (roundsSt t c 2 N tag j).s.length + (2 + 1) - 2 = (roundsSt t c 2 N tag j).s.length + 1 by omega,
    show (roundsSt t c 2 N tag j).s.length + (2 + 1) - 1 = (roundsSt t c 2 N tag j).s.length + 2 by omega,
    getD_mid, getD_mid, getD_mid]
  rw [IntMulCDyn.quadNext_eq]
  simp only [push_def, roundsSt]
  rw [← hrs] at hrl ⊢
  rw [take_succ_getD _ j hrl, rBlock_snoc, hrs, hQ]
  simp [List.getD_eq_getElem?_getD, List.range_succ, Nat.add_assoc]
  have h := roundCoeffs_take (F := F) 1 (scRunC (fun p => stratAt env t.d p tag.toNat) 2 [] c (List.take j rs))
    (env.P (List.take (t.d + j) env.ch) tag.toNat)
  simp [List.getD_eq_getElem?_getD, List.range_succ] at h
  rw [h]


theorem map_getD_range (l : List F) : (List.range l.length).map (fun j => l.getD j zero) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]

/-- **`pointOf` reads the rounds' challenges**: after a sum-check of degree `D` whose claim sits
at `rb`, it pushes the challenges `rs`. -/
theorem pointOf_rounds (t : Tok env) (pre more : List F) (Q : List F → List F) (D : Nat) (pref : List F)
    (c : F) (rs : List F) (hs : t.s = pre ++ c :: rBlock Q D pref c rs ++ more)
    (hl : t.s.length + rs.length + (D + 2) * rs.length + D + 4 < 2 ^ 64) :
    IntMulC.pointOf (H := Model env) t (UInt64.ofNat pre.length) (UInt64.ofNat (D + 2)) (UInt64.ofNat rs.length)
      = ({ t with s := t.s ++ rs } : St F) := by
  have hL : t.s.length = pre.length + 1 + (D + 2) * rs.length + more.length := by
    rw [hs]; simp [rBlock_length]; omega
  unfold IntMulC.pointOf
  conv => rhs; rw [← map_getD_range rs]
  have hn : (UInt64.ofNat rs.length).toNat = rs.length := u_ofNat (by omega)
  refine (pushAll_eq t _ _ (fun j => rs.getD j zero) ?_).trans (by rw [hn])
  intro k hk
  rw [hn] at hk
  have hk2 : (D + 2) * (k + 1) ≤ (D + 2) * rs.length := Nat.mul_le_mul_left _ hk
  rw [Nat.mul_succ] at hk2
  simp only [get_def]
  have e : (UInt64.ofNat pre.length + 1 + UInt64.ofNat (D + 2) * UInt64.ofNat k + (UInt64.ofNat (D + 2) - 2)).toNat
      = pre.length + ((D + 2) * k + D + 1) := by
    have h2 : (UInt64.ofNat (D + 2) - 2).toNat = D := by
      rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, u_sub (by rw [u_ofNat (by omega), u_ofNat (by omega)]; omega),
        u_ofNat (by omega), u_ofNat (by omega)]; omega
    have hm : (UInt64.ofNat (D + 2) * UInt64.ofNat k).toNat = (D + 2) * k := by
      rw [u_mul (by rw [u_ofNat (by omega), u_ofNat (by omega)]; omega), u_ofNat (by omega), u_ofNat (by omega)]
    have h1 : (UInt64.ofNat pre.length + 1).toNat = pre.length + 1 := by
      rw [u_add (by rw [u_ofNat (by omega)]; simp; omega), u_ofNat (by omega)]; rfl
    rw [u_add (by rw [u_add (by rw [h1, hm]; omega), h1, hm, h2]; omega), u_add (by rw [h1, hm]; omega),
      h1, hm, h2]
    omega
  rw [e]
  have h1 : pre.length + ((D + 2) * k + D + 1) < t.s.length := by omega
  rw [getD_left _ _ _ h1, hs, List.append_assoc, getD_mid]
  have h2 : (D + 2) * k + D + 1 < (c :: rBlock Q D pref c rs).length := by
    simp only [List.length_cons, rBlock_length]; omega
  rw [getD_left _ _ _ h2, rBlock_chal Q D rs pref c k hk]

end RoundsRun

/-! ## The verdict only conjoins -/

section OkFlow

variable {env : Env F}

theorem loop_ok_eq {α : Type} (n : UInt64) (f : α → UInt64 → α) (ok : α → Bool)
    (hf : ∀ a i, ok (f a i) = ok a) : ∀ i acc, ok (IntMulC.loop n f i acc) = ok acc := by
  intro i acc
  induction i, acc using IntMulC.loop.induct n f with
  | case1 i acc h ih => rw [IntMulC.loop, dite_eq_left_of_eq_true (eq_true h), ih, hf]
  | case2 i acc h => rw [IntMulC.loop, dite_eq_right_of_eq_false (eq_false h)]

theorem loop_ok_le {α : Type} (n : UInt64) (f : α → UInt64 → α) (ok : α → Bool)
    (hf : ∀ a i, ok (f a i) = true → ok a = true) : ∀ i acc, ok (IntMulC.loop n f i acc) = true → ok acc = true := by
  intro i acc
  induction i, acc using IntMulC.loop.induct n f with
  | case1 i acc h ih =>
    rw [IntMulC.loop, dite_eq_left_of_eq_true (eq_true h)]; intro h'; exact hf _ _ (ih h')
  | case2 i acc h => rw [IntMulC.loop, dite_eq_right_of_eq_false (eq_false h)]; exact id

theorem pushAll_ok (t : Tok env) (n : UInt64) (f : Tok env → UInt64 → Model env) :
    (IntMulC.pushAll t n f).ok = t.ok := by
  unfold IntMulC.pushAll
  refine loop_ok_eq n _ St.ok ?_ 0 t
  intro a i; rfl

theorem cubicRounds_ok (t : Tok env) (c : Model env) (vars tag : UInt64) :
    (IntMulC.cubicRounds t c vars tag).ok = t.ok := by
  unfold IntMulC.cubicRounds
  refine loop_ok_eq vars _ St.ok ?_ 0 _
  intro a i; rfl

theorem quadRounds_ok (t : Tok env) (c : Model env) (vars tag : UInt64) :
    (IntMulC.quadRounds t c vars tag).ok = t.ok := by
  unfold IntMulC.quadRounds
  refine loop_ok_eq vars _ St.ok ?_ 0 _
  intro a i; rfl

theorem pointOf_ok (t : Tok env) (rb w vars : UInt64) : (IntMulC.pointOf (H := Model env) t rb w vars).ok = t.ok :=
  pushAll_ok _ _ _

theorem assertZero_ok (t : Tok env) (h : Model env) :
    (IntMulC.Ops.assertZero t h).ok = (t.ok && @decide ((h : F) = zero) (Classical.propDecidable _)) := rfl

theorem decide_sub_eq (a b : F) :
    @decide (sub a b = zero) (Classical.propDecidable _) = decide (a = b) := by
  simp only [LawfulIntegralDomain.sub_eq_zero_iff]

end OkFlow

end Dsig.Verifier.IntMulCRun
