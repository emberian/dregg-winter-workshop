import SolanaLift.Compile.BushelExp

/-!
# `cellFun` computes `BushelProg.run`

`cellFun_run`: on a memory whose argument and cell slots hold the words of a call, the
`LcnfFun` that `cellFun` writes for a `BushelProg` aborts with the code of the first check of
the call that fails, and otherwise returns `0` with the cells `BushelProg.run` commits at the
cell addresses, or aborts with `rejectCode` when the program rejects. The memories it passes
through are those `Frame` describes. `Kit.Class.cellFun_step` carries it to every class of the
kit: the cells are the class's state after its step and the step's results.

The proof follows the translation: `trBody_run` for bodies (join points for `ite`, a loop of
`forIter`'s iterations for `forRange`), `trProg_run` for programs, then the checks (`trPre_run`)
and the zeroing of the result cells (`fill_run`). Bodies and programs are stated for every
environment of `evalLcnf` that binds the input address, the scratch address and the memory
(`EnvOK`), with the continuation of a body given by what it does from any such environment.
-/

namespace SolanaLift.Compile.Bushel

open PanZk.Bushel PanZk.Pancake PanZk.Compile
open Trjitt.Lcnf Trjitt.Sbpf

set_option autoImplicit false

/-! ## Lists of words -/

theorem gd_set_self (l : List Word) (v : Nat) (w : Word) (h : v < l.length) :
    (l.set v w).getD v 0 = w := by
  simp [List.getD_eq_getElem?_getD, h]

theorem gd_set_ne (l : List Word) (v i : Nat) (w : Word) (h : i ≠ v) :
    (l.set v w).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem gd_append_lt (l l' : List Word) (i : Nat) (h : i < l.length) :
    (l ++ l').getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem gd_append_ge (l l' : List Word) (i : Nat) (h : l.length ≤ i) :
    (l ++ l').getD i 0 = l'.getD (i - l.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem gd_take (l : List Word) (d i : Nat) (h : i < d) : (l.take d).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, h]

/-! ## Memories holding slot environments -/

section Holds

variable {sg : ProgSig} {L : Layout} {inp : UInt64}

theorem Holds.congr {s₁ s₂ : List Word} {mem : GuestMem} (h : Holds sg L inp s₁ mem)
    (hl : s₁.length = s₂.length) (hg : ∀ i, i < s₂.length → s₂.getD i 0 = s₁.getD i 0)
    (hf : s₂.getD (flagIx sg) 0 = 0) : Holds sg L inp s₂ mem :=
  ⟨fun i a hi ha => by rw [hg i hi]; exact h.load i a (by omega) ha, hf⟩

theorem Holds.take {s : List Word} {mem : GuestMem} (h : Holds sg L inp s mem) (d : Nat)
    (hd : flagIx sg < d) : Holds sg L inp (s.take d) mem :=
  ⟨fun i a hi ha => by
    simp only [List.length_take] at hi
    rw [gd_take _ _ _ (by omega)]; exact h.load i a (by omega) ha,
   by rw [gd_take _ _ _ hd]; exact h.flag⟩

/-- After writing `w` at slot `v`'s address, with every other slot below `n` unchanged. -/
theorem Holds.set {s : List Word} {mem mem' : GuestMem} {n : Nat} (h : Holds sg L inp s mem)
    (hn : s.length ≤ n) (v : Nat) (hv : v < s.length) (hvf : v ≠ flagIx sg) (w : Word)
    (hself : ∀ a, slotAddr sg L inp v = some a → mem'.load .b8 a = some (UInt64.ofBitVec w))
    (hother : ∀ j b, j < n → j ≠ v → slotAddr sg L inp j = some b →
      mem'.load .b8 b = mem.load .b8 b) : Holds sg L inp (s.set v w) mem' :=
  ⟨fun i a hi ha => by
    simp only [List.length_set] at hi
    by_cases hiv : i = v
    · subst hiv; rw [gd_set_self _ _ _ hv]; exact hself a ha
    · rw [gd_set_ne _ _ _ _ hiv, hother i a (by omega) hiv ha]; exact h.load i a hi ha,
   by rw [gd_set_ne _ _ _ _ (Ne.symm hvf)]; exact h.flag⟩

/-- After writing `w` at the address of the slot after the environment. -/
theorem Holds.push {s : List Word} {mem mem' : GuestMem} {n : Nat} (h : Holds sg L inp s mem)
    (hn : s.length < n) (hvf : flagIx sg < s.length) (w : Word)
    (hself : ∀ a, slotAddr sg L inp s.length = some a →
      mem'.load .b8 a = some (UInt64.ofBitVec w))
    (hother : ∀ j b, j < n → j ≠ s.length → slotAddr sg L inp j = some b →
      mem'.load .b8 b = mem.load .b8 b) : Holds sg L inp (s ++ [w]) mem' :=
  ⟨fun i a hi ha => by
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hiv : i = s.length
    · subst hiv
      rw [gd_append_ge _ _ _ (Nat.le_refl _), Nat.sub_self]; exact hself a ha
    · rw [gd_append_lt _ _ _ (by omega), hother i a (by omega) hiv ha]
      exact h.load i a (by omega) ha,
   by rw [gd_append_lt _ _ _ hvf]; exact h.flag⟩

end Holds

/-! ## Single steps of `evalLcnf`: join points, guards and exits -/

section Steps

variable (f : Nat) (env : LcnfEnv) (jps : LcnfJpEnv)

theorem step_jpDecl (j : Nat) (ps : List LcnfParam) (body code : LcnfCode) :
    evalLcnf (f + 1) env jps (.jpDecl j ps body code) =
      evalLcnf f env (⟨j, ps, env, body, false⟩ :: jps) code := by
  simp only [evalLcnf]

/-- A jump to the join point at the head of the list, with the token as its argument. -/
theorem step_jmp_tok (j : Nat) (denv : LcnfEnv) (K : LcnfCode) (m : GuestMem)
    (ht : env vTok = some (.memTok m)) :
    evalLcnf (f + 1) env (⟨j, [tokP], denv, K, false⟩ :: jps) (.jmp j [tok]) =
      evalLcnf f (denv.set vTok (.memTok m)) jps K := by
  simp only [evalLcnf, findJpWithTail, beq_self_eq_true, ↓reduceIte, bindJpParams, tokP,
    tok, evalArgMem_var env ht, Bool.false_eq_true]

/-- A jump past a join point with another id. -/
theorem step_jmp_skip (j : Nat) (args : List LcnfArg) (E : LcnfJpEntry) (hE : E.jpId ≠ j) :
    evalLcnf (f + 1) env (E :: jps) (.jmp j args) = evalLcnf (f + 1) env jps (.jmp j args) := by
  have h : (E.jpId == j) = false := beq_false_of_ne hE
  simp only [evalLcnf, findJpWithTail, h, Bool.false_eq_true, ↓reduceIte]

/-- A jump back to the loop at the head of the list. -/
theorem step_jmp_loop (j : Nat) (denv : LcnfEnv) (B : LcnfCode) (x : UInt64) (m : GuestMem)
    (hx : env (vTmp 0) = some (.u64 x)) (ht : env vTok = some (.memTok m)) :
    evalLcnf (f + 1) env (⟨j, [tmpP 0, tokP], denv, B, true⟩ :: jps) (.jmp j [tmp 0, tok]) =
      evalLcnf f ((denv.set (vTmp 0) (.u64 x)).set vTok (.memTok m))
        (⟨j, [tmpP 0, tokP], denv, B, true⟩ :: jps) B := by
  simp only [evalLcnf, findJpWithTail, beq_self_eq_true, ↓reduceIte, bindJpParams, tokP,
    tmpP, tok, tmp, evalArgMem_var env ht, evalArgU64_var env hx]

theorem step_jpLoop (j : Nat) (B : LcnfCode) (m : GuestMem) (ht : env vTok = some (.memTok m)) :
    evalLcnf (f + 1) env jps (.jpLoop j [tmpP 0, tokP] [.litU64 0, tok] B) =
      evalLcnf f ((env.set (vTmp 0) (.u64 0)).set vTok (.memTok m))
        (⟨j, [tmpP 0, tokP], env, B, true⟩ :: jps) B := by
  simp only [evalLcnf, bindJpParams, tokP, tmpP, tok, evalArgMem_var env ht,
    evalArgU64_lit]

theorem step_ret (m : GuestMem) (ht : env vTok = some (.memTok m)) :
    evalLcnf (f + 1) env jps (.ret (.litU64 0) tok) = .ok 0 m := by
  simp only [evalLcnf, tok, evalArgU64_lit, evalArgMem_var env ht]

theorem step_abort (c : UInt64) (m : GuestMem) (ht : env vTok = some (.memTok m)) :
    evalLcnf (f + 1) env jps (.abortWith c tok) = .abort c m := by
  simp only [evalLcnf, tok, evalArgMem_var env ht]

theorem step_assert (a b : LcnfArg) (va vb c : UInt64) (k : LcnfCode) (m : GuestMem)
    (ha : evalArgU64 env a = some va) (hb : evalArgU64 env b = some vb)
    (ht : env vTok = some (.memTok m)) :
    evalLcnf (f + 1) env jps (.assertGuard .eq a b c tok k) =
      if va = vb then evalLcnf f env jps k else .abort c m := by
  simp only [evalLcnf, tok, ha, hb, evalArgMem_var env ht, evalJcc64, beq_iff_eq]

end Steps

/-! ## Writing a slot -/

section Run

variable {sg : ProgSig} {L : Layout} {inp : UInt64} {n : Nat} {R : GuestMem → Prop}
  (hfit : L.fits sg n) (fr : Frame sg L inp n R)
include hfit fr

/-- **Writing slot `v`**: one step, to a memory `R` holds of, in which slot `v` reads the word
    and every other slot below `n` is unchanged. -/
theorem storeSlot_eval (mem : GuestMem) (hR : R mem) (v : Nat) (hv : v < n)
    (hva : sg.nargs ≤ v) (hvf : v ≠ flagIx sg) (w : UInt64) :
    ∃ mem', R mem' ∧ (∀ a, slotAddr sg L inp v = some a → mem'.load .b8 a = some w) ∧
      (∀ j b, j < n → j ≠ v → slotAddr sg L inp j = some b → mem'.load .b8 b = mem.load .b8 b) ∧
      ∀ env y K f jps, EnvOK L inp env mem → evalArgU64 env y = some w →
        evalLcnf (f + 1) env jps (storeSlot sg L v y K) =
          evalLcnf f (env.set vTok (.memTok mem')) jps K := by
  obtain ⟨b, off, hloc⟩ := loc_at_exists sg L v hvf
  obtain ⟨a, ha⟩ : ∃ a, slotAddr sg L inp v = some a := by
    simp only [slotAddr, hloc]; exact ⟨_, rfl⟩
  obtain ⟨mem', hst, hR', hld, hoth⟩ := fr.write mem hR v a w hv hva ha
  refine ⟨mem', hR', fun a' ha' => ?_, hoth, ?_⟩
  · rw [ha] at ha'; cases ha'; exact hld
  · intro env y K f jps hE hy
    obtain ⟨base, hb, haddr⟩ := slot_base sg L inp env n v hfit hv hE.1 b off hloc
    rw [ha] at haddr
    cases haddr
    simp only [storeSlot, hloc]
    exact step_store f env jps b _ y K base w mem mem' hb hy hE.2 hst

/-! ## Bodies -/

/-- Steps that suffice for the code of a body, up to its continuation. -/
def bodyFuel (sg : ProgSig) : BBody → Nat
  | .skip => 0
  | .seq a b => bodyFuel sg a + bodyFuel sg b
  | .set _ e => expFuel sg e + 1
  | .letE e b => expFuel sg e + 1 + bodyFuel sg b
  | .ite c t e => condFuel sg c + max (bodyFuel sg t) (bodyFuel sg e) + 2
  | .forRange k b => k * (bodyFuel sg b + 5) + 4
  | .tick => 0

end Run

/-- The loop body of `forRange k b` at depth `d`: one iteration, or the exit. -/
def forBody (sg : ProgSig) (L : Layout) (k : Nat) (b : BBody) (d j : Nat) : LcnfCode :=
  .ifCond .lt (tmp 0) (.litU64 (UInt64.ofNat k))
    (storeSlot sg L d (tmp 0)
      (trBody sg L b (d + 1) (j + 2)
        (loadSlot sg L d 0
          (.letVal (tmpP 0) (.primOp .add64 (tmp 0) (.litU64 1))
            (.jmp (j + 1) [tmp 0, tok])))))
    (.jmp j [tok])

theorem trBody_forRange (sg : ProgSig) (L : Layout) (k : Nat) (b : BBody) (d j : Nat)
    (K : LcnfCode) :
    trBody sg L (.forRange k b) d j K =
      .jpDecl j [tokP] K (.jpLoop (j + 1) [tmpP 0, tokP] [.litU64 0, tok]
        (forBody sg L k b d j)) := rfl

theorem ofNat_succ (i : Nat) : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
  simp [Nat.add_mod]

theorem ofNat_lt (i N : Nat) (hN : N < 2 ^ 64) (hi : i ≤ N) :
    (UInt64.ofNat i < UInt64.ofNat N) = (i < N) := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hN]

section Run

variable {sg : ProgSig} {L : Layout} {inp : UInt64} {n : Nat} {R : GuestMem → Prop}
  (hfit : L.fits sg n) (fr : Frame sg L inp n R)
include hfit fr

/-- What a body does from any environment, given what its continuation does. -/
def BodyCont (L : Layout) (inp : UInt64) (mem mem' : GuestMem) (code : LcnfCode → LcnfCode)
    (F : Nat) : Prop :=
  ∀ (K : LcnfCode) (jps : LcnfJpEnv) (P : LcnfOutcome) (f : Nat), P ≠ .outOfFuel →
    (∀ env', EnvOK L inp env' mem' → evalLcnf f env' jps K = P) →
    ∀ env, EnvOK L inp env mem → ∀ f', f + F ≤ f' → evalLcnf f' env jps (code K) = P

/-- **The code of a body runs `BBody.run`**: from a memory holding the slot environment, it
    reaches the memory holding the environment after the body, and continues there. -/
theorem trBody_run : ∀ (b : BBody) (d : Nat) (fz : List Nat) (senv : List Word)
    (mem : GuestMem), b.wf d fz = true → senv.length = d → flagIx sg < d →
    d + b.need ≤ n → b.maxLoop < 2 ^ 64 → (∀ v, v < sg.nargs → v ∈ fz) → flagIx sg ∈ fz →
    Holds sg L inp senv mem → R mem →
    ∃ mem', R mem' ∧ Holds sg L inp (b.run senv).1 mem' ∧
      ∀ j, BodyCont L inp mem mem' (trBody sg L b d j) (bodyFuel sg b)
  | .skip, d, fz, senv, mem, _, _, _, _, _, _, _, hH, hR => by
    refine ⟨mem, hR, hH, fun j K jps P f hP hK env hE f' hf' => ?_⟩
    exact evalLcnf_fuel_mono (hK env hE) hP (by simp only [bodyFuel] at hf'; omega)
  | .tick, d, fz, senv, mem, _, _, _, _, _, _, _, hH, hR => by
    refine ⟨mem, hR, hH, fun j K jps P f hP hK env hE f' hf' => ?_⟩
    exact evalLcnf_fuel_mono (hK env hE) hP (by simp only [bodyFuel] at hf'; omega)
  | .seq a b, d, fz, senv, mem, hw, hd, hfl, hn, hml, hfa, hff, hH, hR => by
    simp only [BBody.wf, Bool.and_eq_true] at hw
    simp only [BBody.need] at hn
    simp only [BBody.maxLoop] at hml
    obtain ⟨mem1, hR1, hH1, hc1⟩ := trBody_run a d fz senv mem hw.1 hd hfl (by omega)
      (by omega) hfa hff hH hR
    obtain ⟨mem2, hR2, hH2, hc2⟩ := trBody_run b d fz _ mem1 hw.2
      (by rw [BBody.run_length, hd]) hfl (by omega) (by omega) hfa hff hH1 hR1
    refine ⟨mem2, hR2, hH2, fun j K jps P f hP hK env hE f' hf' => ?_⟩
    simp only [trBody]
    exact hc1 j _ jps P (f + bodyFuel sg b) hP
      (fun env' hE' => hc2 j K jps P f hP hK env' hE' _ (Nat.le_refl _)) env hE f'
      (by simp only [bodyFuel] at hf'; omega)
  | .set v e, d, fz, senv, mem, hw, hd, hfl, hn, _, hfa, hff, hH, hR => by
    simp only [BBody.wf, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hw
    obtain ⟨hv, hvz0, he⟩ := hw
    have hvz : v ∉ fz := by intro hm; simp [hm] at hvz0
    have hvf : v ≠ flagIx sg := fun h => hvz (h ▸ hff)
    have hva : sg.nargs ≤ v := Nat.le_of_not_lt fun h => hvz (hfa v h)
    obtain ⟨mem', hR', hself, hoth, hstep⟩ :=
      storeSlot_eval hfit fr mem hR v (by omega) hva hvf (UInt64.ofBitVec (e.eval senv))
    refine ⟨mem', hR', ?_, fun j K jps P f hP hK env hE f' hf' => ?_⟩
    · simp only [BBody.run]
      exact hH.set (n := n) (by omega) v (by omega) hvf _ hself hoth
    · obtain ⟨env1, hB1, hrun⟩ := trExp_eval hfit hH (by omega) e (by rw [hd]; exact he) 0 env hE
      obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 + expFuel sg e := ⟨f' - 1 - expFuel sg e, by
        simp only [bodyFuel] at hf'; omega⟩
      simp only [trBody]
      rw [hrun, hstep env1 (tmp 0) K g jps hB1.1 (evalArgU64_var env1 hB1.2.1)]
      exact evalLcnf_fuel_mono (hK _ (EnvOK.setTok hB1.1.1 mem')) hP
        (by simp only [bodyFuel] at hf'; omega)
  | .letE e b, d, fz, senv, mem, hw, hd, hfl, hn, hml, hfa, hff, hH, hR => by
    simp only [BBody.wf, Bool.and_eq_true] at hw
    simp only [BBody.need] at hn
    simp only [BBody.maxLoop] at hml
    obtain ⟨mem1, hR1, hself, hoth, hstep⟩ :=
      storeSlot_eval hfit fr mem hR d (by omega) (by simp only [flagIx] at hfl; omega)
        (by omega) (UInt64.ofBitVec (e.eval senv))
    have hH1 : Holds sg L inp (senv ++ [e.eval senv]) mem1 :=
      hH.push (n := n) (by omega) (by omega) _ (by rw [hd]; exact hself) (by rw [hd]; exact hoth)
    obtain ⟨mem2, hR2, hH2, hc2⟩ := trBody_run b (d + 1) fz _ mem1 hw.2
      (by simp [hd]) (by omega) (by omega) hml hfa hff hH1 hR1
    refine ⟨mem2, hR2, ?_, fun j K jps P f hP hK env hE f' hf' => ?_⟩
    · simp only [BBody.run]
      exact hH2.take _ (by omega)
    · obtain ⟨env1, hB1, hrun⟩ := trExp_eval hfit hH (by omega) e (by rw [hd]; exact hw.1)
        0 env hE
      obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 + expFuel sg e := ⟨f' - 1 - expFuel sg e, by
        simp only [bodyFuel] at hf'; omega⟩
      simp only [trBody]
      rw [hrun, hstep env1 (tmp 0) _ g jps hB1.1 (evalArgU64_var env1 hB1.2.1)]
      exact hc2 j K jps P f hP hK _ (EnvOK.setTok hB1.1.1 mem1) g
        (by simp only [bodyFuel] at hf'; omega)
  | .ite c t e, d, fz, senv, mem, hw, hd, hfl, hn, hml, hfa, hff, hH, hR => by
    simp only [BBody.wf, Bool.and_eq_true] at hw
    simp only [BBody.need] at hn
    simp only [BBody.maxLoop] at hml
    obtain ⟨memT, hRT, hHT, hcT⟩ := trBody_run t d fz senv mem hw.2.1 hd hfl (by omega)
      (by omega) hfa hff hH hR
    obtain ⟨memE, hRE, hHE, hcE⟩ := trBody_run e d fz senv mem hw.2.2 hd hfl (by omega)
      (by omega) hfa hff hH hR
    by_cases hc0 : c.eval senv = 0
    · refine ⟨memE, hRE, ?_, fun j K jps P f hP hK env hE f' hf' => ?_⟩
      · simp only [BBody.run, hc0, ↓reduceIte]; exact hHE
      · obtain ⟨env1, hE1, hrun⟩ := trCond_eval hfit hH (by omega) c (by rw [hd]; exact hw.1)
          env hE
        obtain ⟨g, rfl⟩ : ∃ g, f' = g + condFuel sg c + 1 := ⟨f' - condFuel sg c - 1, by
          simp only [bodyFuel] at hf'; omega⟩
        rw [trBody, step_jpDecl, hrun, hc0, ite_eq_left rfl]
        exact hcE (j + 1) _ _ P (f + 1) hP
          (fun env' hE' => (step_jmp_tok f env' jps j env K memE hE'.2).trans
            (hK _ (EnvOK.setTok hE.1 memE))) env1 hE1 g
          (by simp only [bodyFuel] at hf'; omega)
    · refine ⟨memT, hRT, ?_, fun j K jps P f hP hK env hE f' hf' => ?_⟩
      · simp only [BBody.run, hc0, ↓reduceIte]; exact hHT
      · obtain ⟨env1, hE1, hrun⟩ := trCond_eval hfit hH (by omega) c (by rw [hd]; exact hw.1)
          env hE
        obtain ⟨g, rfl⟩ : ∃ g, f' = g + condFuel sg c + 1 := ⟨f' - condFuel sg c - 1, by
          simp only [bodyFuel] at hf'; omega⟩
        rw [trBody, step_jpDecl, hrun, ite_eq_right hc0]
        exact hcT (j + 1) _ _ P (f + 1) hP
          (fun env' hE' => (step_jmp_tok f env' jps j env K memT hE'.2).trans
            (hK _ (EnvOK.setTok hE.1 memT))) env1 hE1 g
          (by simp only [bodyFuel] at hf'; omega)
  | .forRange N b, d, fz, senv, mem, hw, hd, hfl, hn, hml, hfa, hff, hH, hR => by
    simp only [BBody.wf] at hw
    simp only [BBody.need] at hn
    simp only [BBody.maxLoop] at hml
    have hN : N < 2 ^ 64 := by omega
    have loop : ∀ (m i : Nat) (s : List Word) (ms : GuestMem), i + m = N → s.length = d →
        Holds sg L inp s ms → R ms →
        ∃ mem', R mem' ∧ Holds sg L inp (forIter b.run d m i s).1 mem' ∧
          ∀ (j : Nat) (K : LcnfCode) (jps : LcnfJpEnv) (P : LcnfOutcome) (f : Nat),
            P ≠ .outOfFuel → (∀ env', EnvOK L inp env' mem' → evalLcnf f env' jps K = P) →
            ∀ denv, Base L inp denv → ∀ f', f + 2 + m * (bodyFuel sg b + 5) ≤ f' →
              evalLcnf f' ((denv.set (vTmp 0) (.u64 (UInt64.ofNat i))).set vTok (.memTok ms))
                (⟨j + 1, [tmpP 0, tokP], denv, forBody sg L N b d j, true⟩ ::
                  ⟨j, [tokP], denv, K, false⟩ :: jps) (forBody sg L N b d j) = P := by
      intro m
      induction m with
      | zero =>
        intro i s ms hi hs hHs hRs
        refine ⟨ms, hRs, hHs, fun j K jps P f hP hK denv hB f' hf' => ?_⟩
        obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 + 1 := ⟨f' - 2, by omega⟩
        have hx : ((denv.set (vTmp 0) (.u64 (UInt64.ofNat i))).set vTok (.memTok ms)) (vTmp 0) =
            some (.u64 (UInt64.ofNat i)) := by
          rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vTok, vTmp]; omega), LcnfEnv.set_self]
        refine (step_if _ _ _ _ _ _ _ _ _ _ (evalArgU64_var _ hx) (evalArgU64_lit _ _)).trans ?_
        have hlt : evalJcc64 .lt (UInt64.ofNat i) (UInt64.ofNat N) = false := by
          simp only [evalJcc64, ofNat_lt i N hN (by omega)]; simp; omega
        rw [hlt, ite_eq_right (by simp), step_jmp_skip _ _ _ _ _ _ (by simp),
          step_jmp_tok _ _ _ _ _ _ _ (LcnfEnv.set_self _ _ _)]
        exact evalLcnf_fuel_mono (hK _ (EnvOK.setTok hB ms)) hP (by omega)
      | succ m ih =>
        intro i s ms hi hs hHs hRs
        obtain ⟨mem1, hR1, hself, hoth, hstep⟩ :=
          storeSlot_eval hfit fr ms hRs d (by omega) (by simp only [flagIx] at hfl; omega)
            (by omega) (UInt64.ofBitVec (BitVec.ofNat 64 i))
        have hH1 : Holds sg L inp (s ++ [BitVec.ofNat 64 i]) mem1 :=
          hHs.push (n := n) (by omega) (by omega) _ (by rw [hs]; exact hself)
            (by rw [hs]; exact hoth)
        obtain ⟨mem2, hR2, hH2, hc2⟩ := trBody_run b (d + 1) (d :: fz) _ mem1 hw
          (by simp [hs]) (by omega) (by omega) (by omega)
          (fun v hv => List.mem_cons_of_mem _ (hfa v hv)) (List.mem_cons_of_mem _ hff) hH1 hR1
        have hlen2 : (b.run (s ++ [BitVec.ofNat 64 i])).1.length = d + 1 := by
          rw [BBody.run_length]; simp [hs]
        have hfrz : (b.run (s ++ [BitVec.ofNat 64 i])).1.getD d 0 = BitVec.ofNat 64 i := by
          rw [BBody.run_frozen b (d + 1) (d :: fz) _ hw (by simp [hs]) d List.mem_cons_self
            (by omega), gd_append_ge _ _ _ (by omega), hs, Nat.sub_self]
          rfl
        obtain ⟨mem3, hR3, hH3, hc3⟩ := ih (i + 1) _ mem2 (by omega)
          (by rw [List.length_take, hlen2]; omega) (hH2.take d (by omega)) hR2
        refine ⟨mem3, hR3, ?_, fun j K jps P f hP hK denv hB f' hf' => ?_⟩
        · simp only [forIter]; exact hH3
        · have hmul : (m + 1) * (bodyFuel sg b + 5) = m * (bodyFuel sg b + 5) +
              (bodyFuel sg b + 5) := Nat.succ_mul _ _
          obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 + 1 := ⟨f' - 2, by omega⟩
          have hEi : EnvOK L inp ((denv.set (vTmp 0) (.u64 (UInt64.ofNat i))).set vTok
              (.memTok ms)) ms := EnvOK.setTok (hB.setTmp 0 _) ms
          have hx : ((denv.set (vTmp 0) (.u64 (UInt64.ofNat i))).set vTok (.memTok ms))
              (vTmp 0) = some (.u64 (UInt64.ofNat i)) := by
            rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vTok, vTmp]; omega), LcnfEnv.set_self]
          refine (step_if _ _ _ _ _ _ _ _ _ _ (evalArgU64_var _ hx) (evalArgU64_lit _ _)).trans ?_
          have hlt : evalJcc64 .lt (UInt64.ofNat i) (UInt64.ofNat N) = true := by
            simp only [evalJcc64, ofNat_lt i N hN (by omega)]; simp; omega
          rw [hlt, ite_eq_left rfl, hstep _ (tmp 0) _ g _ hEi (evalArgU64_var _ hx)]
          refine hc2 (j + 2) _ _ P (f + 2 + m * (bodyFuel sg b + 5) + 1 + 1 + 1) hP ?_ _
            (EnvOK.setTok (hEi.1) mem1) _ (by omega)
          intro env' hE'
          obtain ⟨env'', hB'', hld⟩ := loadSlot_eval hfit hH2 (by omega) d (by omega) 0 env' hE'
          rw [hfrz] at hB''
          rw [hld]
          refine (step_prim (f + 2 + m * (bodyFuel sg b + 5) + 1) env'' _ (vTmp 0) .add64 (tmp 0)
            (.litU64 1) _ 1 (UInt64.ofNat i + 1) _ (evalArgU64_var _ hB''.2.1)
            (evalArgU64_lit _ _) rfl).trans ?_
          refine (step_jmp_loop (f + 2 + m * (bodyFuel sg b + 5))
            (env''.set (vTmp 0) (.u64 (UInt64.ofNat i + 1))) _ (j + 1) denv _
            (UInt64.ofNat (i + 1)) mem2 (by rw [LcnfEnv.set_self, ofNat_succ])
            (by rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vTok, vTmp]; omega)]
                exact hB''.1.2)).trans ?_
          exact hc3 j K jps P f hP hK denv hB _ (Nat.le_refl _)
    obtain ⟨mem', hR', hH', hc⟩ := loop N 0 senv mem (by omega) hd hH hR
    refine ⟨mem', hR', ?_, fun j K jps P f hP hK env hE f' hf' => ?_⟩
    · simp only [BBody.run]; rw [hd]; exact hH'
    · obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 + 1 := ⟨f' - 2, by
        simp only [bodyFuel] at hf'; omega⟩
      rw [trBody_forRange, step_jpDecl, step_jpLoop _ _ _ _ _ _ hE.2]
      exact hc j K jps P f hP hK env hE.1 g (by simp only [bodyFuel] at hf'; omega)

/-! ## Programs -/

/-- Steps that suffice for the code of a program. -/
def progFuel (sg : ProgSig) : BushelProg → Nat
  | .letE e k => expFuel sg e + 1 + progFuel sg k
  | .block b k => bodyFuel sg b + progFuel sg k
  | .ite c t e => condFuel sg c + max (progFuel sg t) (progFuel sg e)
  | .reject => 1
  | .accept => 1

/-- The outcome of the code for a result of `BushelProg.run`: `0` with the committed cells at
    the cell addresses, or `rejectCode`, in a memory `R` holds of. -/
def ProgOut (sg : ProgSig) (L : Layout) (inp : UInt64) (R : GuestMem → Prop) :
    Option (List Word) → LcnfOutcome → Prop
  | some out, P => ∃ mem', R mem' ∧ P = .ok 0 mem' ∧ ∀ j a, j < sg.ncells →
      slotAddr sg L inp (sg.nargs + j) = some a → mem'.load .b8 a = some (UInt64.ofBitVec (out.getD j 0))
  | none, P => ∃ mem', R mem' ∧ P = .abort rejectCode mem'

omit hfit fr in
theorem cellsOf_getD (sg : ProgSig) (env : List Word) (j : Nat) (hj : j < sg.ncells) :
    (cellsOf sg env).getD j 0 = env.getD (sg.nargs + j) 0 := by
  simp [cellsOf, List.getD_eq_getElem?_getD, hj]

/-- **The code of a program runs `BushelProg.run`.** -/
theorem trProg_run : ∀ (p : BushelProg) (d : Nat) (senv : List Word) (mem : GuestMem),
    p.wf sg d = true → senv.length = d → flagIx sg < d → d + p.need ≤ n →
    p.maxLoop < 2 ^ 64 → Holds sg L inp senv mem → R mem →
    ∃ P, P ≠ .outOfFuel ∧ ProgOut sg L inp R (p.run sg senv).1 P ∧
      ∀ env jps, EnvOK L inp env mem → ∀ f, progFuel sg p ≤ f →
        evalLcnf f env jps (trProg sg L p d) = P
  | .letE e k, d, senv, mem, hw, hd, hfl, hn, hml, hH, hR => by
    simp only [BushelProg.wf, Bool.and_eq_true] at hw
    simp only [BushelProg.need] at hn
    simp only [BushelProg.maxLoop] at hml
    obtain ⟨mem1, hR1, hself, hoth, hstep⟩ :=
      storeSlot_eval hfit fr mem hR d (by omega) (by simp only [flagIx] at hfl; omega)
        (by omega) (UInt64.ofBitVec (e.eval senv))
    have hH1 : Holds sg L inp (senv ++ [e.eval senv]) mem1 :=
      hH.push (n := n) (by omega) (by omega) _ (by rw [hd]; exact hself) (by rw [hd]; exact hoth)
    obtain ⟨P, hP, hout, hrun⟩ := trProg_run k (d + 1) _ mem1 hw.2 (by simp [hd]) (by omega)
      (by omega) hml hH1 hR1
    refine ⟨P, hP, ?_, fun env jps hE f hf => ?_⟩
    · simp only [BushelProg.run]; exact hout
    · obtain ⟨env1, hB1, hexp⟩ := trExp_eval hfit hH (by omega) e (by rw [hd]; exact hw.1)
        0 env hE
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 + expFuel sg e := ⟨f - 1 - expFuel sg e, by
        simp only [progFuel] at hf; omega⟩
      simp only [trProg]
      rw [hexp, hstep env1 (tmp 0) _ g jps hB1.1 (evalArgU64_var env1 hB1.2.1)]
      exact hrun _ jps (EnvOK.setTok hB1.1.1 mem1) g (by simp only [progFuel] at hf; omega)
  | .block b k, d, senv, mem, hw, hd, hfl, hn, hml, hH, hR => by
    simp only [BushelProg.wf, Bool.and_eq_true] at hw
    simp only [BushelProg.need] at hn
    simp only [BushelProg.maxLoop] at hml
    obtain ⟨mem1, hR1, hH1, hc1⟩ := trBody_run hfit fr b d _ senv mem hw.1 hd hfl (by omega)
      (by omega) (fun v hv => List.mem_cons_of_mem _ (List.mem_range.mpr hv))
      List.mem_cons_self hH hR
    obtain ⟨P, hP, hout, hrun⟩ := trProg_run k d _ mem1 hw.2 (by rw [BBody.run_length, hd])
      hfl (by omega) (by omega) hH1 hR1
    refine ⟨P, hP, ?_, fun env jps hE f hf => ?_⟩
    · simp only [BushelProg.run]; exact hout
    · simp only [trProg]
      exact hc1 0 _ jps P (progFuel sg k) hP (fun env' hE' => hrun env' jps hE' _ (Nat.le_refl _))
        env hE f (by simp only [progFuel] at hf; omega)
  | .ite c t e, d, senv, mem, hw, hd, hfl, hn, hml, hH, hR => by
    simp only [BushelProg.wf, Bool.and_eq_true] at hw
    simp only [BushelProg.need] at hn
    simp only [BushelProg.maxLoop] at hml
    obtain ⟨PT, hPT, houtT, hrunT⟩ := trProg_run t d senv mem hw.2.1 hd hfl (by omega)
      (by omega) hH hR
    obtain ⟨PE, hPE, houtE, hrunE⟩ := trProg_run e d senv mem hw.2.2 hd hfl (by omega)
      (by omega) hH hR
    by_cases hc0 : c.eval senv = 0
    · refine ⟨PE, hPE, ?_, fun env jps hE f hf => ?_⟩
      · simp only [BushelProg.run, hc0, ↓reduceIte]; exact houtE
      · obtain ⟨env1, hE1, hcond⟩ := trCond_eval hfit hH (by omega) c (by rw [hd]; exact hw.1)
          env hE
        obtain ⟨g, rfl⟩ : ∃ g, f = g + condFuel sg c := ⟨f - condFuel sg c, by
          simp only [progFuel] at hf; omega⟩
        simp only [trProg]
        rw [hcond, ite_eq_left hc0]
        exact hrunE env1 jps hE1 g (by simp only [progFuel] at hf; omega)
    · refine ⟨PT, hPT, ?_, fun env jps hE f hf => ?_⟩
      · simp only [BushelProg.run, hc0, ↓reduceIte]; exact houtT
      · obtain ⟨env1, hE1, hcond⟩ := trCond_eval hfit hH (by omega) c (by rw [hd]; exact hw.1)
          env hE
        obtain ⟨g, rfl⟩ : ∃ g, f = g + condFuel sg c := ⟨f - condFuel sg c, by
          simp only [progFuel] at hf; omega⟩
        simp only [trProg]
        rw [hcond, ite_eq_right hc0]
        exact hrunT env1 jps hE1 g (by simp only [progFuel] at hf; omega)
  | .reject, d, senv, mem, _, _, _, _, _, _, hR => by
    refine ⟨.abort rejectCode mem, by simp, ⟨mem, hR, rfl⟩, fun env jps hE f hf => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [progFuel] at hf; omega⟩
    exact step_abort g env jps rejectCode mem hE.2
  | .accept, d, senv, mem, _, hd, hfl, _, _, hH, hR => by
    refine ⟨.ok 0 mem, by simp, ⟨mem, hR, rfl, fun j a hj ha => ?_⟩, fun env jps hE f hf => ?_⟩
    · rw [cellsOf_getD sg senv j hj]
      exact hH.load _ a (by simp only [flagIx] at hfl; omega) ha
    · obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [progFuel] at hf; omega⟩
      exact step_ret g env jps mem hE.2

/-! ## Zeroing the result cells -/

/-- `l` with the `c` entries from `s` set to `0`. -/
def fillList : List Word → Nat → Nat → List Word
  | l, _, 0 => l
  | l, s, c + 1 => fillList (l.set s 0) (s + 1) c

omit hfit fr in
theorem fillList_length : ∀ (l : List Word) (s c : Nat), (fillList l s c).length = l.length
  | _, _, 0 => rfl
  | l, s, c + 1 => by simp only [fillList]; rw [fillList_length]; simp

omit hfit fr in
theorem fillList_getD : ∀ (l : List Word) (s c i : Nat),
    (fillList l s c).getD i 0 = if s ≤ i ∧ i < s + c then 0 else l.getD i 0
  | l, s, 0, i => by simp only [fillList]; split <;> first | rfl | omega
  | l, s, c + 1, i => by
    simp only [fillList]
    rw [fillList_getD]
    by_cases his : i = s
    · subst his
      have h0 : (l.set i 0).getD i 0 = 0 := by
        by_cases hl : i < l.length
        · exact gd_set_self _ _ _ hl
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
      rw [ite_eq_right (show ¬(i + 1 ≤ i ∧ i < i + 1 + c) by omega),
        ite_eq_left (show i ≤ i ∧ i < i + (c + 1) by omega)]
      exact h0
    · rw [gd_set_ne _ _ _ _ his]
      by_cases h1 : s + 1 ≤ i ∧ i < s + 1 + c
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]

/-- **Zeroing cells `j .. j + cnt - 1`**, with temporary `0` holding `0`. -/
theorem fill_run : ∀ (cnt j : Nat) (s : List Word) (mem : GuestMem),
    s.length = flagIx sg + 1 → j + cnt ≤ sg.ncells → flagIx sg + 1 ≤ n →
    Holds sg L inp s mem → R mem →
    ∃ mem', R mem' ∧ Holds sg L inp (fillList s (sg.nargs + j) cnt) mem' ∧
      ∀ (K : LcnfCode) (jps : LcnfJpEnv) (P : LcnfOutcome) (f : Nat),
        (∀ env', EnvOK L inp env' mem' → env' (vTmp 0) = some (.u64 0) →
          evalLcnf f env' jps K = P) →
        ∀ env, EnvOK L inp env mem → env (vTmp 0) = some (.u64 0) →
          evalLcnf (f + cnt) env jps (fillCells sg L j cnt K) = P
  | 0, j, s, mem, _, _, _, hH, hR => ⟨mem, hR, hH, fun K jps P f hK env hE h0 => hK env hE h0⟩
  | cnt + 1, j, s, mem, hs, hj, hn, hH, hR => by
    obtain ⟨mem1, hR1, hself, hoth, hstep⟩ :=
      storeSlot_eval hfit fr mem hR (sg.nargs + j) (by simp only [flagIx] at hn; omega)
        (by omega) (by simp only [flagIx]; omega) (UInt64.ofBitVec 0)
    have hH1 : Holds sg L inp (s.set (sg.nargs + j) 0) mem1 :=
      hH.set (n := n) (by omega) _ (by simp only [flagIx] at hs; omega)
        (by simp only [flagIx]; omega) 0 hself hoth
    obtain ⟨mem2, hR2, hH2, hc⟩ := fill_run cnt (j + 1) _ mem1 (by rw [List.length_set, hs])
      (by omega) hn hH1 hR1
    refine ⟨mem2, hR2, hH2, fun K jps P f hK env hE h0 => ?_⟩
    simp only [fillCells]
    rw [show f + (cnt + 1) = (f + cnt) + 1 from by omega,
      hstep env (tmp 0) _ (f + cnt) jps hE (evalArgU64_var env h0)]
    exact hc K jps P f hK _ (EnvOK.setTok hE.1 mem1)
      (by rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vTok, vTmp]; omega)]; exact h0)

end Run

/-! ## The checks on the input -/

/-- Steps of the code of the checks. -/
def preFuel : List Pre → Nat
  | [] => 0
  | .is .. :: ps => 2 + preFuel ps
  | .same .. :: ps => 3 + preFuel ps

/-- **The code of the checks**: it aborts with the first failing check's code and the memory it
    was given, or continues with the input address and the memory as they were. -/
theorem trPre_run (mem : GuestMem) (inp : UInt64) : ∀ (pre : List Pre) (env : LcnfEnv),
    env vInp = some (.u64 inp) → env vTok = some (.memTok mem) → (∀ q ∈ pre, q.fits) →
    (∀ q ∈ pre, (q.holds? mem inp).isSome) →
    match preFail mem inp pre with
    | some c => ∀ k f jps, preFuel pre ≤ f → evalLcnf f env jps (trPre pre k) = .abort c mem
    | none => ∃ env', env' vInp = some (.u64 inp) ∧ env' vTok = some (.memTok mem) ∧
        ∀ k f jps, evalLcnf (f + preFuel pre) env jps (trPre pre k) = evalLcnf f env' jps k
  | [], env, hi, ht, _, _ => ⟨env, hi, ht, fun _ _ _ => rfl⟩
  | .is w off v code :: ps, env, hi, ht, hfits, hsome => by
    have hoff : off < 32768 := hfits _ List.mem_cons_self
    obtain ⟨x, hx⟩ : ∃ x, mem.load w (inp + UInt64.ofNat off) = some x := by
      have := hsome _ List.mem_cons_self
      simp only [Pre.holds?] at this
      cases h : mem.load w (inp + UInt64.ofNat off) with
      | none => rw [h] at this; cases this
      | some x => exact ⟨x, rfl⟩
    have hx' : mem.load w (effMemAddr inp (Int16.ofNat off)) = some x := by
      rw [effMemAddr_ofNat' _ _ hoff]; exact hx
    let env1 := (env.set (vTmp 0) (.u64 x)).set vTok (.memTok mem)
    have hi1 : env1 vInp = some (.u64 inp) := by
      simp only [env1]
      rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vInp, vTok]; omega),
        LcnfEnv.set_ne _ _ _ _ (by simp only [vInp, vTmp]; omega)]; exact hi
    have ht1 : env1 vTok = some (.memTok mem) := LcnfEnv.set_self _ _ _
    have hx1 : env1 (vTmp 0) = some (.u64 x) := by
      simp only [env1]
      rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vTok, vTmp]; omega), LcnfEnv.set_self]
    have IH := trPre_run mem inp ps env1 hi1 ht1 (fun q hq => hfits q (List.mem_cons_of_mem _ hq))
      (fun q hq => hsome q (List.mem_cons_of_mem _ hq))
    have hstep : ∀ k g jps, evalLcnf (g + 1 + 1) env jps (trPre (.is w off v code :: ps) k) =
        if x = v then evalLcnf g env1 jps (trPre ps k) else .abort code mem := by
      intro k g jps
      simp only [trPre]
      rw [step_loadW (g + 1) env jps 0 vInp w _ _ inp x mem hi ht hx']
      exact step_assert g env1 jps _ _ x v code _ mem (evalArgU64_var _ hx1) (evalArgU64_lit _ _)
        ht1
    by_cases hxv : x = v
    · have hpf : preFail mem inp (.is w off v code :: ps) = preFail mem inp ps := by
        simp only [preFail, Pre.holds?, hx, Option.map_some, hxv, beq_self_eq_true, ↓reduceIte]
      rw [hpf]
      revert IH
      cases preFail mem inp ps with
      | some c =>
        intro IH k f jps hf
        obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 + 1 := ⟨f - 2, by simp only [preFuel] at hf; omega⟩
        rw [hstep, ite_eq_left hxv]
        exact IH k g jps (by simp only [preFuel] at hf; omega)
      | none =>
        intro IH
        obtain ⟨env', hi', ht', hrun⟩ := IH
        refine ⟨env', hi', ht', fun k f jps => ?_⟩
        rw [show f + preFuel (.is w off v code :: ps) = (f + preFuel ps) + 1 + 1 from by
          simp only [preFuel]; omega, hstep, ite_eq_left hxv]
        exact hrun k f jps
    · have hpf : preFail mem inp (.is w off v code :: ps) = some code := by
        have : (x == v) = false := beq_false_of_ne hxv
        simp only [preFail, Pre.holds?, hx, Option.map_some, this, Option.some.injEq,
          Bool.false_eq_true, ↓reduceIte, Pre.code]
      rw [hpf]
      intro k f jps hf
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 + 1 := ⟨f - 2, by simp only [preFuel] at hf; omega⟩
      rw [hstep, ite_eq_right hxv]
  | .same o₁ o₂ code :: ps, env, hi, ht, hfits, hsome => by
    have hoff : o₁ < 32768 ∧ o₂ < 32768 := hfits _ List.mem_cons_self
    obtain ⟨x, y, hx, hy⟩ : ∃ x y, mem.load .b8 (inp + UInt64.ofNat o₁) = some x ∧
        mem.load .b8 (inp + UInt64.ofNat o₂) = some y := by
      have := hsome _ List.mem_cons_self
      simp only [Pre.holds?] at this
      cases h1 : mem.load .b8 (inp + UInt64.ofNat o₁) with
      | none => rw [h1] at this; cases this
      | some x =>
        cases h2 : mem.load .b8 (inp + UInt64.ofNat o₂) with
        | none => rw [h1, h2] at this; cases this
        | some y => exact ⟨x, y, rfl, rfl⟩
    have hx' : mem.load .b8 (effMemAddr inp (Int16.ofNat o₁)) = some x := by
      rw [effMemAddr_ofNat' _ _ hoff.1]; exact hx
    have hy' : mem.load .b8 (effMemAddr inp (Int16.ofNat o₂)) = some y := by
      rw [effMemAddr_ofNat' _ _ hoff.2]; exact hy
    let env1 := (env.set (vTmp 0) (.u64 x)).set vTok (.memTok mem)
    let env2 := (env1.set (vTmp 1) (.u64 y)).set vTok (.memTok mem)
    have hi1 : env1 vInp = some (.u64 inp) := by
      simp only [env1]
      rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vInp, vTok]; omega),
        LcnfEnv.set_ne _ _ _ _ (by simp only [vInp, vTmp]; omega)]; exact hi
    have ht1 : env1 vTok = some (.memTok mem) := LcnfEnv.set_self _ _ _
    have hi2 : env2 vInp = some (.u64 inp) := by
      simp only [env2]
      rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vInp, vTok]; omega),
        LcnfEnv.set_ne _ _ _ _ (by simp only [vInp, vTmp]; omega)]; exact hi1
    have ht2 : env2 vTok = some (.memTok mem) := LcnfEnv.set_self _ _ _
    have hx2 : env2 (vTmp 0) = some (.u64 x) := by
      simp only [env2, env1]
      rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vTok, vTmp]; omega),
        LcnfEnv.set_ne _ _ _ _ (by simp only [vTmp]; omega),
        LcnfEnv.set_ne _ _ _ _ (by simp only [vTok, vTmp]; omega), LcnfEnv.set_self]
    have hy2 : env2 (vTmp 1) = some (.u64 y) := by
      simp only [env2]
      rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vTok, vTmp]; omega), LcnfEnv.set_self]
    have IH := trPre_run mem inp ps env2 hi2 ht2 (fun q hq => hfits q (List.mem_cons_of_mem _ hq))
      (fun q hq => hsome q (List.mem_cons_of_mem _ hq))
    have hstep : ∀ k g jps, evalLcnf (g + 1 + 1 + 1) env jps
        (trPre (.same o₁ o₂ code :: ps) k) =
        if x = y then evalLcnf g env2 jps (trPre ps k) else .abort code mem := by
      intro k g jps
      simp only [trPre]
      rw [step_loadW (g + 1 + 1) env jps 0 vInp .b8 _ _ inp x mem hi ht hx',
        step_loadW (g + 1) env1 jps 1 vInp .b8 _ _ inp y mem hi1 ht1 hy']
      exact step_assert g env2 jps _ _ x y code _ mem (evalArgU64_var _ hx2)
        (evalArgU64_var _ hy2) ht2
    by_cases hxy : x = y
    · have hpf : preFail mem inp (.same o₁ o₂ code :: ps) = preFail mem inp ps := by
        simp only [preFail, Pre.holds?, hx, hy, hxy, beq_self_eq_true, ↓reduceIte]
      rw [hpf]
      revert IH
      cases preFail mem inp ps with
      | some c =>
        intro IH k f jps hf
        obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 + 1 + 1 := ⟨f - 3, by simp only [preFuel] at hf; omega⟩
        rw [hstep, ite_eq_left hxy]
        exact IH k g jps (by simp only [preFuel] at hf; omega)
      | none =>
        intro IH
        obtain ⟨env', hi', ht', hrun⟩ := IH
        refine ⟨env', hi', ht', fun k f jps => ?_⟩
        rw [show f + preFuel (.same o₁ o₂ code :: ps) = (f + preFuel ps) + 1 + 1 + 1 from by
          simp only [preFuel]; omega, hstep, ite_eq_left hxy]
        exact hrun k f jps
    · have hpf : preFail mem inp (.same o₁ o₂ code :: ps) = some code := by
        have : (x == y) = false := beq_false_of_ne hxy
        simp only [preFail, Pre.holds?, hx, hy, this, Option.some.injEq, Bool.false_eq_true,
          ↓reduceIte, Pre.code]
      rw [hpf]
      intro k f jps hf
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 + 1 + 1 := ⟨f - 3, by simp only [preFuel] at hf; omega⟩
      rw [hstep, ite_eq_right hxy]

/-! ## The function -/

theorem gd_replicate (m i : Nat) : (List.replicate m (0 : Word)).getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- The slot environment after the result cells are zeroed is the one `Kit.Class.env_eq`
    starts every call from. -/
theorem startEnv_getD (sg : ProgSig) (args cells : List Word) (k : Nat)
    (hargs : args.length = sg.nargs) (hcells : cells.length = sg.ncells) (hk : k ≤ sg.ncells)
    (i : Nat) :
    (opEnv args (cells.take k ++ List.replicate (sg.ncells - k) 0)).getD i 0 =
      (fillList (args ++ cells ++ [0]) (sg.nargs + k) (sg.ncells - k)).getD i 0 := by
  rw [fillList_getD]
  simp only [opEnv]
  have hlx : (cells.take k ++ List.replicate (sg.ncells - k) 0).length = sg.ncells := by
    simp [hcells]; omega
  have hlT : (args ++ (cells.take k ++ List.replicate (sg.ncells - k) 0)).length =
      sg.nargs + sg.ncells := by simp only [List.length_append, hargs, hlx]
  have hlS : (args ++ cells).length = sg.nargs + sg.ncells := by
    simp only [List.length_append, hargs, hcells]
  have hlk : (cells.take k).length = k := by simp [hcells]; omega
  by_cases h1 : i < sg.nargs
  · rw [ite_eq_right (by omega), gd_append_lt _ _ _ (by omega), gd_append_lt _ _ _ (by omega),
      gd_append_lt _ _ _ (by omega), gd_append_lt _ _ _ (by omega)]
  by_cases h2 : i < sg.nargs + k
  · have l : (args ++ (cells.take k ++ List.replicate (sg.ncells - k) 0) ++ [0]).getD i 0 =
        cells.getD (i - sg.nargs) 0 := by
      rw [gd_append_lt _ _ _ (by omega), gd_append_ge _ _ _ (by omega),
        gd_append_lt _ _ _ (by omega), hargs]
      simp [List.getD_eq_getElem?_getD, show i - sg.nargs < k by omega]
    have r : (args ++ cells ++ [0]).getD i 0 = cells.getD (i - sg.nargs) 0 := by
      rw [gd_append_lt _ _ _ (by omega), gd_append_ge _ _ _ (by omega), hargs]
    rw [ite_eq_right (by omega), l, r]
  by_cases h3 : i < sg.nargs + sg.ncells
  · have l : (args ++ (cells.take k ++ List.replicate (sg.ncells - k) 0) ++ [0]).getD i 0 =
        0 := by
      rw [gd_append_lt _ _ _ (by omega), gd_append_ge _ _ _ (by omega),
        gd_append_ge _ _ _ (by omega)]
      exact gd_replicate _ _
    rw [ite_eq_left (by omega), l]
  · rw [ite_eq_right (by omega), gd_append_ge _ _ _ (by omega), gd_append_ge _ _ _ (by omega), hlT,
      hlS]

/-- Fuel that suffices for every run of `cellFun sg L pre k p`. -/
def cellFuel (sg : ProgSig) (pre : List Pre) (k : Nat) (p : BushelProg) : Nat :=
  preFuel pre + 2 + (sg.ncells - k) + progFuel sg p

theorem evalLcnfFun_cellFun (fuel : Nat) (sg : ProgSig) (L : Layout) (pre : List Pre) (k : Nat)
    (p : BushelProg) (inp : UInt64) (mem : GuestMem) :
    evalLcnfFun fuel (cellFun sg L pre k p) [inp] mem =
      evalLcnf fuel ((LcnfEnv.empty.set vInp (.u64 inp)).set vTok (.memTok mem)) []
        (trPre pre (.letVal ⟨vStk, .many⟩ (.arg (.litU64 L.scratch))
          (.letVal (tmpP 0) (.arg (.litU64 0))
            (fillCells sg L k (sg.ncells - k) (trProg sg L p (sg.nargs + sg.ncells + 1)))))) :=
  rfl

/-- **`cellFun` computes `BushelProg.run`.** On a memory whose argument and cell slots hold
    `args` and `cells`, the function aborts with the code of the first check in `pre` that
    fails, with memory untouched; otherwise it returns `0` with the cells `p.run` commits (from
    the environment with cells `k ..` zeroed) at the cell addresses, or aborts with
    `rejectCode` when `p.run` rejects. Every final memory is one `R` holds of.

    The caller discharges: `hok` and `hk` by `decide` at the program (`Kit.Class.ok`,
    `Kit.Class.k_le` for a class); `hn`, `hfit` and `hprefit` from the layout, by arithmetic on
    numerals; `fr`, `hR`, `hpre` and `hmem` from the memory the runtime builds for the call. -/
theorem cellFun_run (sg : ProgSig) (L : Layout) (pre : List Pre) (k : Nat) (p : BushelProg)
    (hok : p.ok sg = true) (hk : k ≤ sg.ncells)
    (n : Nat) (hn : sg.nargs + sg.ncells + 1 + p.need ≤ n) (hfit : L.fits sg n)
    (hprefit : ∀ q ∈ pre, q.fits)
    (inp : UInt64) (R : GuestMem → Prop) (fr : Frame sg L inp n R)
    (mem : GuestMem) (hR : R mem)
    (hpre : ∀ q ∈ pre, (q.holds? mem inp).isSome)
    (args cells : List Word) (hargs : args.length = sg.nargs) (hcells : cells.length = sg.ncells)
    (hmem : ∀ i a, i < sg.nargs + sg.ncells → slotAddr sg L inp i = some a →
      mem.load .b8 a = some (UInt64.ofBitVec ((args ++ cells).getD i 0)))
    (fuel : Nat) (hfuel : cellFuel sg pre k p ≤ fuel) :
    match preFail mem inp pre with
    | some code => evalLcnfFun fuel (cellFun sg L pre k p) [inp] mem = .abort code mem
    | none =>
      match (p.run sg (opEnv args (cells.take k ++ List.replicate (sg.ncells - k) 0))).1 with
      | some out => ∃ mem', R mem' ∧
          evalLcnfFun fuel (cellFun sg L pre k p) [inp] mem = .ok 0 mem' ∧
          ∀ j a, j < sg.ncells → slotAddr sg L inp (sg.nargs + j) = some a →
            mem'.load .b8 a = some (UInt64.ofBitVec (out.getD j 0))
      | none => ∃ mem', R mem' ∧
          evalLcnfFun fuel (cellFun sg L pre k p) [inp] mem = .abort rejectCode mem' := by
  obtain ⟨_, _, hml, hw⟩ := BushelProg.ok_parts hok
  have hi0 : ((LcnfEnv.empty.set vInp (.u64 inp)).set vTok (.memTok mem)) vInp =
      some (.u64 inp) := by
    rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vInp, vTok]; omega), LcnfEnv.set_self]
  have hP := trPre_run mem inp pre _ hi0 (LcnfEnv.set_self _ _ _) hprefit hpre
  simp only [cellFuel] at hfuel
  split
  · rename_i code hc
    rw [hc] at hP
    rw [evalLcnfFun_cellFun]
    exact hP _ fuel [] (by omega)
  · rename_i hc
    rw [hc] at hP
    obtain ⟨env1, hi1, ht1, hrun1⟩ := hP
    -- the memory holds the call's words before the cells are zeroed
    have hS0 : Holds sg L inp (args ++ cells ++ [0]) mem := by
      refine ⟨fun i a hi ha => ?_, ?_⟩
      · have hif : i ≠ flagIx sg := by
          intro h
          simp only [slotAddr, (loc_zero_iff sg L i).mpr h, reduceCtorEq] at ha
        have hlt : i < sg.nargs + sg.ncells := by
          simp only [List.length_append, List.length_singleton, hargs, hcells] at hi
          simp only [flagIx] at hif; omega
        rw [gd_append_lt _ _ _ (by simp only [List.length_append, hargs, hcells]; omega)]
        exact hmem i a hlt ha
      · rw [gd_append_ge _ _ _ (by simp only [List.length_append, hargs, hcells, flagIx]; omega)]
        simp only [List.length_append, hargs, hcells, flagIx, Nat.sub_self]; rfl
    obtain ⟨memF, hRF, hHF, hcF⟩ := fill_run hfit fr (sg.ncells - k) k _ mem
      (by simp only [List.length_append, List.length_singleton, hargs, hcells, flagIx])
      (by omega) (by simp only [flagIx]; omega) hS0 hR
    have hlenT : (opEnv args (cells.take k ++ List.replicate (sg.ncells - k) 0)).length =
        sg.nargs + sg.ncells + 1 := by
      simp only [opEnv, List.length_append, List.length_take, List.length_replicate,
        List.length_singleton, hargs, hcells]; omega
    have hHT : Holds sg L inp (opEnv args (cells.take k ++ List.replicate (sg.ncells - k) 0))
        memF :=
      hHF.congr (by
          rw [fillList_length, hlenT]
          simp only [List.length_append, List.length_singleton, hargs, hcells])
        (fun i _ => startEnv_getD sg args cells k hargs hcells hk i)
        (by rw [startEnv_getD sg args cells k hargs hcells hk]; exact hHF.flag)
    obtain ⟨P, hPne, hout, hrunP⟩ := trProg_run hfit fr p (sg.nargs + sg.ncells + 1) _ memF hw
      hlenT (by simp only [flagIx]; omega) hn hml hHT hRF
    have heval : evalLcnfFun fuel (cellFun sg L pre k p) [inp] mem = P := by
      rw [evalLcnfFun_cellFun]
      obtain ⟨g, rfl⟩ : ∃ g, fuel = (g + (sg.ncells - k)) + 1 + 1 + preFuel pre :=
        ⟨fuel - preFuel pre - 2 - (sg.ncells - k), by omega⟩
      rw [hrun1]
      have hE3 : EnvOK L inp (((env1.set vStk (.u64 L.scratch)).set (vTmp 0) (.u64 0))) mem :=
        ⟨⟨by rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vInp, vTmp]; omega),
              LcnfEnv.set_ne _ _ _ _ (by simp only [vInp, vStk]; omega)]; exact hi1,
            by rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vStk, vTmp]; omega),
              LcnfEnv.set_self]⟩,
          by rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vTok, vTmp]; omega),
            LcnfEnv.set_ne _ _ _ _ (by simp only [vTok, vStk]; omega)]; exact ht1⟩
      refine (step_letVal _ env1 [] vStk _ L.scratch _ rfl).trans ?_
      refine (step_letVal _ _ [] (vTmp 0) _ 0 _ rfl).trans ?_
      exact hcF _ [] P g (fun env' hE' _ => hrunP env' [] hE' g (by omega)) _ hE3
        (LcnfEnv.set_self _ _ _)
    split
    · rename_i out hres
      rw [hres] at hout
      obtain ⟨mem', hR', hPeq, hcells'⟩ := hout
      exact ⟨mem', hR', heval.trans hPeq, hcells'⟩
    · rename_i hres
      rw [hres] at hout
      obtain ⟨mem', hR', hPeq⟩ := hout
      exact ⟨mem', hR', heval.trans hPeq⟩

end SolanaLift.Compile.Bushel
