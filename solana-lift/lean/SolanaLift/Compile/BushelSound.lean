import SolanaLift.Compile.BushelExp

/-!
# `cellFun` computes `BushelProg.run`

`cellFun_run`: on a memory whose argument and cell slots hold the words of a call, the
`LcnfFun` that `cellFun` writes for a `BushelProg` aborts with the code of the first check of
`pre` that fails; otherwise, when the program accepts, it leaves the cells `BushelProg.run`
commits at the cell addresses and then aborts with the code of the first check of `post` that
fails on that memory or returns `0`, and when the program rejects it aborts with `rejectCode`.
The memories it passes through are those `Frame` describes. `Kit.Class.cellFun_step` carries it
to every class of the kit: the cells are the class's state after its step and the step's
results.

The proof follows the translation: the checks (`trChk_run`, `trChks_run`, `trPre_run`, a join
point for a group that a zero word skips), `trBody_run` for bodies (join points for `ite`, a
loop of `forIter`'s iterations for `forRange`), `trProg_run` for programs whose `accept` is any
code with a stated outcome, `withExit_run` for the exit through the checks `post`, and the
zeroing of the result cells (`fill_run`). Bodies and programs are stated for every environment
of `evalLcnf` that binds the base register, the scratch address and the memory (`EnvOK`), with
the continuation given by what it does from any such environment.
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

/-! ## The checks -/

/-- What the code of the checks needs of the environment: the base register and the memory. -/
def PreEnv (L : Layout) (inp : UInt64) (env : LcnfEnv) (mem : GuestMem) : Prop :=
  env vBase = some (.u64 (inp + UInt64.ofNat L.mid)) ∧ env vTok = some (.memTok mem)

/-- After a load into temporary `r`. -/
theorem PreEnv.load {L : Layout} {inp : UInt64} {env : LcnfEnv} {mem : GuestMem}
    (h : PreEnv L inp env mem) (r : Nat) (x : UInt64) :
    PreEnv L inp ((env.set (vTmp r) (.u64 x)).set vTok (.memTok mem)) mem :=
  ⟨by rw [LcnfEnv.set_ne _ _ _ _ (by simp [vBase, vTok]),
      LcnfEnv.set_ne _ _ _ _ (by simp only [vBase, vTmp]; omega)]; exact h.1,
   LcnfEnv.set_self _ _ _⟩

/-- An environment with the base register, after the memory token is bound. -/
theorem PreEnv.tok {L : Layout} {inp : UInt64} {env : LcnfEnv} {m : GuestMem}
    (h : env vBase = some (.u64 (inp + UInt64.ofNat L.mid))) :
    PreEnv L inp (env.set vTok (.memTok m)) m :=
  ⟨by rw [LcnfEnv.set_ne _ _ _ _ (by simp [vBase, vTok])]; exact h, LcnfEnv.set_self _ _ _⟩

/-- The outcome of checks whose first failure is `o`, in memory `m`, before a continuation whose
    outcome is `P`. -/
def failOr (o : Option UInt64) (m : GuestMem) (P : LcnfOutcome) : LcnfOutcome :=
  match o with
  | some c => .abort c m
  | none => P

theorem failOr_ne (o : Option UInt64) (m : GuestMem) (P : LcnfOutcome) (h : P ≠ .outOfFuel) :
    failOr o m P ≠ .outOfFuel := by
  cases o
  · exact h
  · simp [failOr]

theorem failOr_preFail_cons (m : GuestMem) (inp : UInt64) (q : Pre) (ps : List Pre)
    (P : LcnfOutcome) :
    failOr (preFail m inp (q :: ps)) m P =
      failOr (q.fail m inp) m (failOr (preFail m inp ps) m P) := by
  simp only [preFail]
  cases q.fail m inp <;> rfl

/-- Steps of the code of a comparison. -/
def chkFuel : Chk → Nat
  | .is .. => 2
  | .same .. => 3

def chksFuel : List Chk → Nat
  | [] => 0
  | c :: cs => chkFuel c + chksFuel cs

/-- Steps that suffice for the code of the checks. -/
def preFuel : List Pre → Nat
  | [] => 0
  | .chk c :: ps => chkFuel c + preFuel ps
  | .unlessZero _ cs :: ps => chksFuel cs + 4 + preFuel ps

/-- **The code of a comparison** continues when it holds and aborts with its code otherwise, the
    memory unchanged. -/
theorem trChk_run (L : Layout) (inp : UInt64) (mem : GuestMem) (c : Chk) (hfit : c.fits L)
    (hmap : (c.holds? mem inp).isSome) (env : LcnfEnv) (hE : PreEnv L inp env mem) :
    ∃ env', PreEnv L inp env' mem ∧ ∀ k f jps,
      evalLcnf (f + chkFuel c) env jps (trChk L c k) =
        if c.holds? mem inp = some true then evalLcnf f env' jps k else .abort c.code mem := by
  cases c with
  | is w off v code =>
    obtain ⟨x, hx⟩ : ∃ x, mem.load w (inp + UInt64.ofNat off) = some x := by
      simp only [Chk.holds?] at hmap
      cases h : mem.load w (inp + UInt64.ofNat off) with
      | none => rw [h] at hmap; cases hmap
      | some x => exact ⟨x, rfl⟩
    have hx' : mem.load w (effMemAddr (inp + UInt64.ofNat L.mid) (L.rel off)) = some x := by
      rw [effMemAddr_rel L inp off hfit]; exact hx
    have hE1 := hE.load 0 x
    refine ⟨_, hE1, fun k f jps => ?_⟩
    have hx1 : ((env.set (vTmp 0) (.u64 x)).set vTok (.memTok mem)) (vTmp 0) = some (.u64 x) := by
      rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vTok, vTmp]; omega), LcnfEnv.set_self]
    show evalLcnf (f + 1 + 1) env jps (trChk L (.is w off v code) k) = _
    simp only [trChk, tmp]
    rw [step_loadW (f + 1) env jps 0 vBase w _ _ _ x mem hE.1 hE.2 hx',
      step_assert f _ jps _ _ x v code _ mem (evalArgU64_var _ hx1) (evalArgU64_lit _ _) hE1.2]
    simp only [Chk.holds?, hx, Option.map_some, Chk.code]
    by_cases hxv : x = v <;> simp [hxv]
  | same o₁ o₂ code =>
    obtain ⟨x, y, hx, hy⟩ : ∃ x y, mem.load .b8 (inp + UInt64.ofNat o₁) = some x ∧
        mem.load .b8 (inp + UInt64.ofNat o₂) = some y := by
      simp only [Chk.holds?] at hmap
      cases h1 : mem.load .b8 (inp + UInt64.ofNat o₁) with
      | none => rw [h1] at hmap; cases hmap
      | some x =>
        cases h2 : mem.load .b8 (inp + UInt64.ofNat o₂) with
        | none => rw [h1, h2] at hmap; cases hmap
        | some y => exact ⟨x, y, rfl, rfl⟩
    have hx' : mem.load .b8 (effMemAddr (inp + UInt64.ofNat L.mid) (L.rel o₁)) = some x := by
      rw [effMemAddr_rel L inp o₁ hfit.1]; exact hx
    have hy' : mem.load .b8 (effMemAddr (inp + UInt64.ofNat L.mid) (L.rel o₂)) = some y := by
      rw [effMemAddr_rel L inp o₂ hfit.2]; exact hy
    have hE1 := hE.load 0 x
    have hE2 := hE1.load 1 y
    refine ⟨_, hE2, fun k f jps => ?_⟩
    have hx2 : ((((env.set (vTmp 0) (.u64 x)).set vTok (.memTok mem)).set (vTmp 1) (.u64 y)).set
        vTok (.memTok mem)) (vTmp 0) = some (.u64 x) := by
      rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vTok, vTmp]; omega),
        LcnfEnv.set_ne _ _ _ _ (by simp only [vTmp]; omega),
        LcnfEnv.set_ne _ _ _ _ (by simp only [vTok, vTmp]; omega), LcnfEnv.set_self]
    have hy2 : ((((env.set (vTmp 0) (.u64 x)).set vTok (.memTok mem)).set (vTmp 1) (.u64 y)).set
        vTok (.memTok mem)) (vTmp 1) = some (.u64 y) := by
      rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vTok, vTmp]; omega), LcnfEnv.set_self]
    show evalLcnf (f + 1 + 1 + 1) env jps (trChk L (.same o₁ o₂ code) k) = _
    simp only [trChk, tmp]
    rw [step_loadW (f + 1 + 1) env jps 0 vBase .b8 _ _ _ x mem hE.1 hE.2 hx',
      step_loadW (f + 1) _ jps 1 vBase .b8 _ _ _ y mem hE1.1 hE1.2 hy',
      step_assert f _ jps _ _ x y code _ mem (evalArgU64_var _ hx2) (evalArgU64_var _ hy2) hE2.2]
    simp only [Chk.holds?, hx, hy, Chk.code]
    by_cases hxy : x = y <;> simp [hxy]

/-- **The code of a list of comparisons**: it aborts with the code of the first that does not
    hold, or continues with `k`, whose outcome from any environment with the base register and
    the memory is `P`. -/
theorem trChks_run (L : Layout) (inp : UInt64) (mem : GuestMem) (k : LcnfCode) (jps : LcnfJpEnv)
    (P : LcnfOutcome) (f : Nat) (hP : P ≠ .outOfFuel)
    (hK : ∀ env', PreEnv L inp env' mem → evalLcnf f env' jps k = P) :
    ∀ (cs : List Chk), (∀ c ∈ cs, c.fits L) → (∀ c ∈ cs, (c.holds? mem inp).isSome) →
    ∀ env, PreEnv L inp env mem → ∀ f', f + chksFuel cs ≤ f' →
      evalLcnf f' env jps (trChks L cs k) = failOr (chkFail mem inp cs) mem P
  | [], _, _, env, hE, f', hf' =>
    evalLcnf_fuel_mono (hK env hE) hP (by simp only [chksFuel] at hf'; omega)
  | c :: cs, hfit, hmap, env, hE, f', hf' => by
    obtain ⟨env1, hE1, hrun⟩ := trChk_run L inp mem c (hfit c List.mem_cons_self)
      (hmap c List.mem_cons_self) env hE
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + chkFuel c := ⟨f' - chkFuel c, by
      simp only [chksFuel] at hf'; omega⟩
    simp only [trChks]
    rw [hrun]
    simp only [chkFail]
    by_cases h : c.holds? mem inp = some true
    · rw [ite_eq_left h, ite_eq_left h]
      exact trChks_run L inp mem k jps P f hP hK cs
        (fun c' h' => hfit c' (List.mem_cons_of_mem _ h'))
        (fun c' h' => hmap c' (List.mem_cons_of_mem _ h')) env1 hE1 g
        (by simp only [chksFuel] at hf'; omega)
    · rw [ite_eq_right h, ite_eq_right h]; rfl

/-- **The code of the checks**: it aborts with the code of the first check that fails and the
    memory it was given, or continues with `k`, whose outcome from any environment with the base
    register and the memory is `P`. A group that a zero word skips is a join point whose body is
    the rest of the checks and `k`. -/
theorem trPre_run (L : Layout) (inp : UInt64) (mem : GuestMem) (k : LcnfCode) (jps : LcnfJpEnv)
    (P : LcnfOutcome) (f : Nat) (hP : P ≠ .outOfFuel)
    (hK : ∀ env', PreEnv L inp env' mem → evalLcnf f env' jps k = P) :
    ∀ (pre : List Pre), (∀ q ∈ pre, q.fits L) → (∀ q ∈ pre, q.mapped mem inp) →
    ∀ env, PreEnv L inp env mem → ∀ f', f + preFuel pre ≤ f' →
      evalLcnf f' env jps (trPre L pre k) = failOr (preFail mem inp pre) mem P
  | [], _, _, env, hE, f', hf' =>
    evalLcnf_fuel_mono (hK env hE) hP (by simp only [preFuel] at hf'; omega)
  | .chk c :: ps, hfit, hmap, env, hE, f', hf' => by
    have IH := trPre_run L inp mem k jps P f hP hK ps
      (fun q h' => hfit q (List.mem_cons_of_mem _ h'))
      (fun q h' => hmap q (List.mem_cons_of_mem _ h'))
    obtain ⟨env1, hE1, hrun⟩ := trChk_run L inp mem c (hfit _ List.mem_cons_self)
      (hmap _ List.mem_cons_self) env hE
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + chkFuel c := ⟨f' - chkFuel c, by
      simp only [preFuel] at hf'; omega⟩
    simp only [trPre]
    rw [hrun, failOr_preFail_cons]
    by_cases h : c.holds? mem inp = some true
    · have hq : Pre.fail mem inp (.chk c) = none := by simp [Pre.fail, chkFail, h]
      rw [hq, ite_eq_left h]
      exact IH env1 hE1 g (by simp only [preFuel] at hf'; omega)
    · have hq : Pre.fail mem inp (.chk c) = some c.code := by simp [Pre.fail, chkFail, h]
      rw [hq, ite_eq_right h]; rfl
  | .unlessZero off cs :: ps, hfit, hmap, env, hE, f', hf' => by
    have IH := trPre_run L inp mem k jps P f hP hK ps
      (fun q h' => hfit q (List.mem_cons_of_mem _ h'))
      (fun q h' => hmap q (List.mem_cons_of_mem _ h'))
    obtain ⟨hr, hcf⟩ := hfit _ List.mem_cons_self
    obtain ⟨hm0, hcm⟩ := hmap _ List.mem_cons_self
    obtain ⟨x, hx⟩ : ∃ x, mem.load .b8 (inp + UInt64.ofNat off) = some x :=
      Option.isSome_iff_exists.mp hm0
    have hx' : mem.load .b8 (effMemAddr (inp + UInt64.ofNat L.mid) (L.rel off)) = some x := by
      rw [effMemAddr_rel L inp off hr]; exact hx
    have hE1 := hE.load 0 x
    have hx1 : ((env.set (vTmp 0) (.u64 x)).set vTok (.memTok mem)) (vTmp 0) = some (.u64 x) := by
      rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vTok, vTmp]; omega), LcnfEnv.set_self]
    have hJ : ∀ env', PreEnv L inp env' mem → ∀ h, f + preFuel ps + 1 ≤ h →
        evalLcnf h env' (⟨preJp, [tokP], env, trPre L ps k, false⟩ :: jps) (.jmp preJp [tok]) =
          failOr (preFail mem inp ps) mem P := by
      intro env' hE' h hh
      obtain ⟨h0, rfl⟩ : ∃ h0, h = h0 + 1 := ⟨h - 1, by omega⟩
      rw [step_jmp_tok h0 env' jps preJp env _ mem hE'.2]
      exact IH _ (PreEnv.tok hE.1) h0 (by omega)
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 + 1 + 1 := ⟨f' - 3, by simp only [preFuel] at hf'; omega⟩
    simp only [trPre]
    rw [step_jpDecl, step_loadW (g + 1) env _ 0 vBase .b8 _ _ _ x mem hE.1 hE.2 hx',
      step_if g _ _ .ne (tmp 0) (.litU64 0) x 0 _ _ (evalArgU64_var _ hx1) (evalArgU64_lit _ _),
      failOr_preFail_cons]
    by_cases h0 : x = 0
    · subst h0
      have hq : Pre.fail mem inp (.unlessZero off cs) = none := by simp [Pre.fail, hx]
      have hj : evalJcc64 .ne (0 : UInt64) 0 = false := by simp [evalJcc64]
      rw [hq, hj, ite_eq_right (by simp)]
      exact hJ _ hE1 g (by simp only [preFuel] at hf'; omega)
    · have hq : Pre.fail mem inp (.unlessZero off cs) = chkFail mem inp cs := by
        simp [Pre.fail, hx, h0]
      have hj : evalJcc64 .ne x 0 = true := by simp [evalJcc64, h0]
      rw [hq, hj, ite_eq_left rfl]
      exact trChks_run L inp mem _ _ _ (f + preFuel ps + 1) (failOr_ne _ _ _ hP)
        (fun env' hE' => hJ env' hE' _ (Nat.le_refl _)) cs hcf hcm _ hE1 g
        (by simp only [preFuel] at hf'; omega)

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
  obtain ⟨a, ha⟩ : ∃ a, slotAddr sg L inp v = some a := by
    cases h : loc sg L v with
    | zero => exact absurd ((loc_zero_iff sg L v).mp h) hvf
    | input off => exact ⟨inp + UInt64.ofNat off, by simp only [slotAddr, h]⟩
    | scratch off => exact ⟨L.scratch + UInt64.ofNat off, by simp only [slotAddr, h]⟩
  obtain ⟨mem', hst, hR', hld, hoth⟩ := fr.write mem hR v a w hv hva ha
  refine ⟨mem', hR', fun a' ha' => ?_, hoth, ?_⟩
  · rw [ha] at ha'; cases ha'; exact hld
  · intro env y K f jps hE hy
    obtain ⟨b, o, base, hb, haddr, -, hstore⟩ := slot_base sg L inp env n v hfit hv hE.1 hvf
    rw [ha] at haddr
    cases haddr
    rw [hstore]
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

/-- Steps that suffice for the code of a program whose `accept` takes `a` steps. -/
def progFuel (sg : ProgSig) (a : Nat) : BushelProg → Nat
  | .letE e k => expFuel sg e + 1 + progFuel sg a k
  | .block b k => bodyFuel sg b + progFuel sg a k
  | .ite c t e => condFuel sg c + max (progFuel sg a t) (progFuel sg a e)
  | .reject => 1
  | .accept => a

/-- The outcome of the code for a result of `BushelProg.run`: what `accept` does (`Acc`) in a
    memory with the committed cells at the cell addresses, or `rejectCode`, in a memory `R`
    holds of. -/
def ProgOut (sg : ProgSig) (L : Layout) (inp : UInt64) (R : GuestMem → Prop)
    (Acc : GuestMem → LcnfOutcome) : Option (List Word) → LcnfOutcome → Prop
  | some out, P => ∃ mem', R mem' ∧ P = Acc mem' ∧ ∀ j a, j < sg.ncells →
      slotAddr sg L inp (sg.nargs + j) = some a → mem'.load .b8 a = some (UInt64.ofBitVec (out.getD j 0))
  | none, P => ∃ mem', R mem' ∧ P = .abort rejectCode mem'

omit hfit fr in
theorem cellsOf_getD (sg : ProgSig) (env : List Word) (j : Nat) (hj : j < sg.ncells) :
    (cellsOf sg env).getD j 0 = env.getD (sg.nargs + j) 0 := by
  simp [cellsOf, List.getD_eq_getElem?_getD, hj]

/-- **The code of a program runs `BushelProg.run`**, when its `accept` is code `acc` whose
    outcome, from every memory `R` holds of and in every list of join points `J` admits, is
    `Acc` of the memory. -/
theorem trProg_run (acc : LcnfCode) (J : LcnfJpEnv → Prop) (Acc : GuestMem → LcnfOutcome)
    (a : Nat)
    (hacc : ∀ jps, J jps → ∀ m env, R m → EnvOK L inp env m → ∀ f, a ≤ f →
      evalLcnf f env jps acc = Acc m)
    (hAcc : ∀ m, R m → Acc m ≠ .outOfFuel) :
    ∀ (p : BushelProg) (d : Nat) (senv : List Word) (mem : GuestMem),
    p.wf sg d = true → senv.length = d → flagIx sg < d → d + p.need ≤ n →
    p.maxLoop < 2 ^ 64 → Holds sg L inp senv mem → R mem →
    ∃ P, P ≠ .outOfFuel ∧ ProgOut sg L inp R Acc (p.run sg senv).1 P ∧
      ∀ env jps, J jps → EnvOK L inp env mem → ∀ f, progFuel sg a p ≤ f →
        evalLcnf f env jps (trProg sg L acc p d) = P
  | .letE e k, d, senv, mem, hw, hd, hfl, hn, hml, hH, hR => by
    simp only [BushelProg.wf, Bool.and_eq_true] at hw
    simp only [BushelProg.need] at hn
    simp only [BushelProg.maxLoop] at hml
    obtain ⟨mem1, hR1, hself, hoth, hstep⟩ :=
      storeSlot_eval hfit fr mem hR d (by omega) (by simp only [flagIx] at hfl; omega)
        (by omega) (UInt64.ofBitVec (e.eval senv))
    have hH1 : Holds sg L inp (senv ++ [e.eval senv]) mem1 :=
      hH.push (n := n) (by omega) (by omega) _ (by rw [hd]; exact hself) (by rw [hd]; exact hoth)
    obtain ⟨P, hP, hout, hrun⟩ := trProg_run acc J Acc a hacc hAcc k (d + 1) _ mem1 hw.2
      (by simp [hd]) (by omega) (by omega) hml hH1 hR1
    refine ⟨P, hP, ?_, fun env jps hJ hE f hf => ?_⟩
    · simp only [BushelProg.run]; exact hout
    · obtain ⟨env1, hB1, hexp⟩ := trExp_eval hfit hH (by omega) e (by rw [hd]; exact hw.1)
        0 env hE
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 + expFuel sg e := ⟨f - 1 - expFuel sg e, by
        simp only [progFuel] at hf; omega⟩
      simp only [trProg]
      rw [hexp, hstep env1 (tmp 0) _ g jps hB1.1 (evalArgU64_var env1 hB1.2.1)]
      exact hrun _ jps hJ (EnvOK.setTok hB1.1.1 mem1) g (by simp only [progFuel] at hf; omega)
  | .block b k, d, senv, mem, hw, hd, hfl, hn, hml, hH, hR => by
    simp only [BushelProg.wf, Bool.and_eq_true] at hw
    simp only [BushelProg.need] at hn
    simp only [BushelProg.maxLoop] at hml
    obtain ⟨mem1, hR1, hH1, hc1⟩ := trBody_run hfit fr b d _ senv mem hw.1 hd hfl (by omega)
      (by omega) (fun v hv => List.mem_cons_of_mem _ (List.mem_range.mpr hv))
      List.mem_cons_self hH hR
    obtain ⟨P, hP, hout, hrun⟩ := trProg_run acc J Acc a hacc hAcc k d _ mem1 hw.2
      (by rw [BBody.run_length, hd]) hfl (by omega) (by omega) hH1 hR1
    refine ⟨P, hP, ?_, fun env jps hJ hE f hf => ?_⟩
    · simp only [BushelProg.run]; exact hout
    · simp only [trProg]
      exact hc1 bodyJp _ jps P (progFuel sg a k) hP
        (fun env' hE' => hrun env' jps hJ hE' _ (Nat.le_refl _))
        env hE f (by simp only [progFuel] at hf; omega)
  | .ite c t e, d, senv, mem, hw, hd, hfl, hn, hml, hH, hR => by
    simp only [BushelProg.wf, Bool.and_eq_true] at hw
    simp only [BushelProg.need] at hn
    simp only [BushelProg.maxLoop] at hml
    obtain ⟨PT, hPT, houtT, hrunT⟩ := trProg_run acc J Acc a hacc hAcc t d senv mem hw.2.1 hd
      hfl (by omega) (by omega) hH hR
    obtain ⟨PE, hPE, houtE, hrunE⟩ := trProg_run acc J Acc a hacc hAcc e d senv mem hw.2.2 hd
      hfl (by omega) (by omega) hH hR
    by_cases hc0 : c.eval senv = 0
    · refine ⟨PE, hPE, ?_, fun env jps hJ hE f hf => ?_⟩
      · simp only [BushelProg.run, hc0, ↓reduceIte]; exact houtE
      · obtain ⟨env1, hE1, hcond⟩ := trCond_eval hfit hH (by omega) c (by rw [hd]; exact hw.1)
          env hE
        obtain ⟨g, rfl⟩ : ∃ g, f = g + condFuel sg c := ⟨f - condFuel sg c, by
          simp only [progFuel] at hf; omega⟩
        simp only [trProg]
        rw [hcond, ite_eq_left hc0]
        exact hrunE env1 jps hJ hE1 g (by simp only [progFuel] at hf; omega)
    · refine ⟨PT, hPT, ?_, fun env jps hJ hE f hf => ?_⟩
      · simp only [BushelProg.run, hc0, ↓reduceIte]; exact houtT
      · obtain ⟨env1, hE1, hcond⟩ := trCond_eval hfit hH (by omega) c (by rw [hd]; exact hw.1)
          env hE
        obtain ⟨g, rfl⟩ : ∃ g, f = g + condFuel sg c := ⟨f - condFuel sg c, by
          simp only [progFuel] at hf; omega⟩
        simp only [trProg]
        rw [hcond, ite_eq_right hc0]
        exact hrunT env1 jps hJ hE1 g (by simp only [progFuel] at hf; omega)
  | .reject, d, senv, mem, _, _, _, _, _, _, hR => by
    refine ⟨.abort rejectCode mem, by simp, ⟨mem, hR, rfl⟩, fun env jps _ hE f hf => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [progFuel] at hf; omega⟩
    exact step_abort g env jps rejectCode mem hE.2
  | .accept, d, senv, mem, _, hd, hfl, _, _, hH, hR => by
    refine ⟨Acc mem, hAcc mem hR, ⟨mem, hR, rfl, fun j a' hj ha => ?_⟩,
      fun env jps hJ hE f hf => ?_⟩
    · rw [cellsOf_getD sg senv j hj]
      exact hH.load _ a' (by simp only [flagIx] at hfl; omega) ha
    · simp only [trProg]
      exact hacc jps hJ mem env hR hE f (by simp only [progFuel] at hf; omega)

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

/-! ## The exit -/

/-- The outcome of an accepted call in memory `m`: the checks `post`, then `0`. -/
def exitOut (inp : UInt64) (post : List Pre) (m : GuestMem) : LcnfOutcome :=
  failOr (preFail m inp post) m (.ok 0 m)

/-- **The program with its exit**: `accept` makes the checks `post` on the memory the program
    left and returns `0`. -/
theorem withExit_run (post : List Pre) (hpostfit : ∀ q ∈ post, q.fits L)
    (hpost : ∀ m, R m → ∀ q ∈ post, q.mapped m inp) (p : BushelProg) (senv : List Word)
    (mem : GuestMem) (hw : p.wf sg (sg.nargs + sg.ncells + 1) = true)
    (hd : senv.length = sg.nargs + sg.ncells + 1) (hn : sg.nargs + sg.ncells + 1 + p.need ≤ n)
    (hml : p.maxLoop < 2 ^ 64) (hH : Holds sg L inp senv mem) (hR : R mem) :
    ∃ P, P ≠ .outOfFuel ∧ ProgOut sg L inp R (exitOut inp post) (p.run sg senv).1 P ∧
      ∀ env, EnvOK L inp env mem → ∀ f, progFuel sg (preFuel post + 2) p + 1 ≤ f →
        evalLcnf f env [] (withExit sg L post p) = P := by
  have hAcc : ∀ m, R m → exitOut inp post m ≠ .outOfFuel := fun m _ => failOr_ne _ _ _ (by simp)
  cases post with
  | nil =>
    obtain ⟨P, hP, hout, hrun⟩ := trProg_run hfit fr (.ret (.litU64 0) tok) (fun _ => True)
      (exitOut inp []) (preFuel [] + 2)
      (fun jps _ m env _ hE f hf => by
        obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [preFuel] at hf; omega⟩
        exact step_ret g env jps m hE.2)
      hAcc p _ senv mem hw hd (by simp only [flagIx]; omega) hn hml hH hR
    exact ⟨P, hP, hout, fun env hE f hf => hrun env [] trivial hE f (by omega)⟩
  | cons q qs =>
    obtain ⟨P, hP, hout, hrun⟩ := trProg_run hfit fr (.jmp accJp [tok])
      (fun jps => ∃ denv rest, denv vBase = some (.u64 (inp + UInt64.ofNat L.mid)) ∧
        jps = ⟨accJp, [tokP], denv, trPre L (q :: qs) (.ret (.litU64 0) tok), false⟩ :: rest)
      (exitOut inp (q :: qs)) (preFuel (q :: qs) + 2)
      (fun jps hJ m env hm hE f hf => by
        obtain ⟨denv, rest, hdb, rfl⟩ := hJ
        obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        rw [step_jmp_tok g env rest accJp denv _ m hE.2]
        exact trPre_run L inp m (.ret (.litU64 0) tok) rest (.ok 0 m) 1 (by simp)
          (fun env' hE' => step_ret 0 env' rest m hE'.2) (q :: qs) hpostfit (hpost m hm)
          _ (PreEnv.tok hdb) g (by omega))
      hAcc p _ senv mem hw hd (by simp only [flagIx]; omega) hn hml hH hR
    refine ⟨P, hP, hout, fun env hE f hf => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    show evalLcnf (g + 1) env [] (.jpDecl accJp [tokP] (trPre L (q :: qs) (.ret (.litU64 0) tok))
      (trProg sg L (.jmp accJp [tok]) p (sg.nargs + sg.ncells + 1))) = P
    rw [step_jpDecl]
    exact hrun env _ ⟨env, [], hE.1.base, rfl⟩ hE g (by omega)

end Run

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

/-- Fuel that suffices for every run of `cellFun sg L pre post k p`. -/
def cellFuel (sg : ProgSig) (pre post : List Pre) (k : Nat) (p : BushelProg) : Nat :=
  preFuel pre + (sg.ncells - k) + progFuel sg (preFuel post + 2) p + 4

theorem evalLcnfFun_cellFun (fuel : Nat) (sg : ProgSig) (L : Layout) (pre post : List Pre)
    (k : Nat) (p : BushelProg) (inp : UInt64) (mem : GuestMem) :
    evalLcnfFun fuel (cellFun sg L pre post k p) [inp] mem =
      evalLcnf fuel ((LcnfEnv.empty.set vInp (.u64 inp)).set vTok (.memTok mem)) []
        (.letVal ⟨vBase, .many⟩ (.primOp .add64 (.var vInp) (.litU64 (UInt64.ofNat L.mid)))
          (trPre L pre (.letVal ⟨vStk, .many⟩ (.arg (.litU64 L.scratch))
            (.letVal (tmpP 0) (.arg (.litU64 0))
              (fillCells sg L k (sg.ncells - k) (withExit sg L post p)))))) :=
  rfl

/-- **`cellFun` computes `BushelProg.run`.** On a memory whose argument and cell slots hold
    `args` and `cells`, the function aborts with the code of the first check in `pre` that
    fails, with memory untouched. Otherwise, when `p.run` (from the environment with cells
    `k ..` zeroed) accepts, it reaches a memory with the cells `p.run` commits at the cell
    addresses and there aborts with the code of the first check in `post` that fails or returns
    `0`; when `p.run` rejects, it aborts with `rejectCode`. Every final memory is one `R` holds
    of.

    The caller discharges: `hok` and `hk` by `decide` at the program (`Kit.Class.ok`,
    `Kit.Class.k_le` for a class); `hn`, `hfit`, `hprefit` and `hpostfit` from the layout, by
    arithmetic on numerals; `fr`, `hR`, `hpre`, `hpost` and `hmem` from the memory the runtime
    builds for the call (`hpost` for every memory of the frame: the program writes only slots). -/
theorem cellFun_run (sg : ProgSig) (L : Layout) (pre post : List Pre) (k : Nat) (p : BushelProg)
    (hok : p.ok sg = true) (hk : k ≤ sg.ncells)
    (n : Nat) (hn : sg.nargs + sg.ncells + 1 + p.need ≤ n) (hfit : L.fits sg n)
    (hprefit : ∀ q ∈ pre, q.fits L) (hpostfit : ∀ q ∈ post, q.fits L)
    (inp : UInt64) (R : GuestMem → Prop) (fr : Frame sg L inp n R)
    (mem : GuestMem) (hR : R mem)
    (hpre : ∀ q ∈ pre, q.mapped mem inp)
    (hpost : ∀ mem', R mem' → ∀ q ∈ post, q.mapped mem' inp)
    (args cells : List Word) (hargs : args.length = sg.nargs) (hcells : cells.length = sg.ncells)
    (hmem : ∀ i a, i < sg.nargs + sg.ncells → slotAddr sg L inp i = some a →
      mem.load .b8 a = some (UInt64.ofBitVec ((args ++ cells).getD i 0)))
    (fuel : Nat) (hfuel : cellFuel sg pre post k p ≤ fuel) :
    match preFail mem inp pre with
    | some code => evalLcnfFun fuel (cellFun sg L pre post k p) [inp] mem = .abort code mem
    | none =>
      match (p.run sg (opEnv args (cells.take k ++ List.replicate (sg.ncells - k) 0))).1 with
      | some out => ∃ mem', R mem' ∧
          (∀ j a, j < sg.ncells → slotAddr sg L inp (sg.nargs + j) = some a →
            mem'.load .b8 a = some (UInt64.ofBitVec (out.getD j 0))) ∧
          evalLcnfFun fuel (cellFun sg L pre post k p) [inp] mem =
            match preFail mem' inp post with
            | some code => .abort code mem'
            | none => .ok 0 mem'
      | none => ∃ mem', R mem' ∧
          evalLcnfFun fuel (cellFun sg L pre post k p) [inp] mem = .abort rejectCode mem' := by
  obtain ⟨_, _, hml, hw⟩ := BushelProg.ok_parts hok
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
  obtain ⟨P, hPne, hout, hrunP⟩ := withExit_run hfit fr post hpostfit hpost p _ memF hw hlenT
    hn hml hHT hRF
  have heval : evalLcnfFun fuel (cellFun sg L pre post k p) [inp] mem =
      failOr (preFail mem inp pre) mem P := by
    rw [evalLcnfFun_cellFun]
    simp only [cellFuel] at hfuel
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by omega⟩
    have hi0 : ((LcnfEnv.empty.set vInp (.u64 inp)).set vTok (.memTok mem)) vInp =
        some (.u64 inp) := by
      rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vInp, vTok]; omega), LcnfEnv.set_self]
    rw [step_prim g _ [] vBase .add64 (.var vInp) (.litU64 _) inp _
      (inp + UInt64.ofNat L.mid) _ (evalArgU64_var _ hi0) (evalArgU64_lit _ _) rfl]
    refine trPre_run L inp mem _ [] P
      (progFuel sg (preFuel post + 2) p + 1 + (sg.ncells - k) + 1 + 1) hPne ?_ pre hprefit hpre
      _ ⟨LcnfEnv.set_self _ _ _, by
        rw [LcnfEnv.set_ne _ _ _ _ (by simp [vBase, vTok])]; exact LcnfEnv.set_self _ _ _⟩
      g (by omega)
    intro env' hE'
    have hE3 : EnvOK L inp ((env'.set vStk (.u64 L.scratch)).set (vTmp 0) (.u64 0)) mem :=
      ⟨⟨by rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vBase, vTmp]; omega),
            LcnfEnv.set_ne _ _ _ _ (by simp only [vBase, vStk]; omega)]; exact hE'.1,
          by rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vStk, vTmp]; omega),
            LcnfEnv.set_self]⟩,
        by rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vTok, vTmp]; omega),
          LcnfEnv.set_ne _ _ _ _ (by simp only [vTok, vStk]; omega)]; exact hE'.2⟩
    refine (step_letVal _ env' [] vStk _ L.scratch _ rfl).trans ?_
    refine (step_letVal _ _ [] (vTmp 0) _ 0 _ rfl).trans ?_
    exact hcF _ [] P _ (fun env'' hE'' _ => hrunP env'' hE'' _ (Nat.le_refl _)) _ hE3
      (LcnfEnv.set_self _ _ _)
  split
  · rename_i code hc
    rw [heval, hc]; rfl
  · rename_i hc
    rw [heval, hc]
    split
    · rename_i out hres
      rw [hres] at hout
      obtain ⟨mem', hR', hPeq, hcells'⟩ := hout
      refine ⟨mem', hR', hcells', ?_⟩
      rw [hPeq]
      simp only [exitOut]
      cases preFail mem' inp post <;> rfl
    · rename_i hres
      rw [hres] at hout
      obtain ⟨mem', hR', hPeq⟩ := hout
      exact ⟨mem', hR', hPeq⟩

end SolanaLift.Compile.Bushel
