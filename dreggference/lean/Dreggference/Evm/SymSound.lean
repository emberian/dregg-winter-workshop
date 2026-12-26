-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymStore
import Dreggference.Evm.SymCreate
import Dreggference.Evm.SymExtern

/-!
# The lifted tree is the frame's run

`lift_cont`: when `lift` (`exec` or `trace`) lifts a tree from bytecode, then for every call
context whose code is those bytes (`getOp` is its decoder and `jumpOk` accepts only jump
destinations), whose call data and fork satisfy the lift's `Cfg`, and for every frame state that
is the symbolic state, `Jaune.Frame.run` from the lifted program counter has the outcome of the
tree wherever the tree is not `off`: the same success, revert or exceptional halt, the same
returned bytes, and the same final state apart from the stack and memory the frame discards.

A closed tree (`Tree.closed`: no guard, no observation) is never `off` (`Tree.run_ne_off`), so
for it the statement is an equality. `run_entry` specialises `exec` to a call frame at its first
instruction, empty stack and empty memory, with the recipient's storage at entry; `trace_entry`
does the same for `trace`, with any observations.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-! ## Helpers -/

theorem Cont.of_len {env : Env} {σ : SymState} {k : Tree}
    (h : σ.stack.length ≤ 1024 → Cont env σ k) : Cont env σ k :=
  fun s hm => h hm.len s hm

/-- A state whose stack reads the same in `env`. -/
theorem Cont.of_stack {env : Env} {σ : SymState} {st : List Expr} {k : Tree}
    (heq : st.map (Expr.eval env) = σ.stack.map (Expr.eval env)) (hl : st.length = σ.stack.length)
    (hk : Cont env { σ with stack := st } k) : Cont env σ k := by
  intro s hm
  exact hk s ⟨by rw [hm.stack, heq], by rw [hl]; exact hm.len, hm.mem, hm.size, hm.aligned, hm.store,
    hm.rd⟩

theorem map_set_eval {env : Env} : ∀ (l : List Expr) (p : Nat) (e x : Expr), l[p]? = some e →
    x.eval env = e.eval env → (l.set p x).map (Expr.eval env) = l.map (Expr.eval env)
  | [], _, _, _, h, _ => by cases h
  | y :: l, 0, e, x, h, hx => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [hx]
  | y :: l, p + 1, e, x, h, hx => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.set_cons_succ, List.map_cons, map_set_eval l p e x h hx]

/-- **Making operands literal.** `conc` changes only the stack, and only where its guards hold. -/
theorem conc_cont {env : Env} {ev : Option Steps} :
    ∀ (ps : List Nat) (σ : SymState) {g : Tree → Tree} {σ₁ : SymState}, conc ev ps σ = (g, σ₁) →
      (∃ st, σ₁ = { σ with stack := st } ∧ st.length = σ.stack.length) ∧
      ∀ k, Cont env σ₁ k → Cont env σ (g k)
  | [], σ, g, σ₁, h => by
    simp only [conc, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨σ.stack, rfl, rfl⟩, fun _ hk => hk⟩
  | p :: ps, σ, g, σ₁, h => by
    simp only [conc] at h
    have step : ∀ {g₁ : Tree → Tree} {σ₀ : SymState},
        (∃ st, σ₀ = { σ with stack := st } ∧ st.length = σ.stack.length) →
        (∀ k, Cont env σ₀ k → Cont env σ (g₁ k)) →
        (match conc ev ps σ₀ with | (g₂, σ₂) => (g₁ ∘ g₂, σ₂)) = (g, σ₁) →
        (∃ st, σ₁ = { σ with stack := st } ∧ st.length = σ.stack.length) ∧
          ∀ k, Cont env σ₁ k → Cont env σ (g k) := by
      intro g₁ σ₀ ⟨st₀, h₀, hl₀⟩ hc₀ h
      cases hr : conc ev ps σ₀ with
      | mk g₂ σ₂ =>
        rw [hr] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨⟨st₂, h₂, hl₂⟩, hc₂⟩ := conc_cont ps σ₀ hr
        refine ⟨⟨st₂, by rw [h₂, h₀], by rw [hl₂, h₀, hl₀]⟩, fun k hk => hc₀ _ (hc₂ k hk)⟩
    split at h
    · rename_i e he
      split at h
      · rename_i g₁ v hl
        refine step ⟨_, rfl, by simp⟩ (fun k hk => ?_) h
        exact litOf_cont hl fun hv => Cont.of_stack (st := σ.stack.set p (.lit v))
          (map_set_eval _ _ _ _ he (by rw [hv]; rfl)) (by simp) hk
      · exact step ⟨σ.stack, rfl, rfl⟩ (fun _ hk => hk) h
    · exact step ⟨σ.stack, rfl, rfl⟩ (fun _ hk => hk) h

theorem conc_at {ev : Option Steps} {ps : List Nat} {σ σ₁ : SymState} {g : Tree → Tree}
    (h : conc ev ps σ = (g, σ₁)) : σ₁.pc = σ.pc ∧ σ₁.stack.length = σ.stack.length := by
  obtain ⟨⟨st, rfl, hl⟩, _⟩ := conc_cont (env := { ctx := default, store := fun _ => 0 }) ps σ h
  exact ⟨rfl, hl⟩

/-! ## `EXP` at the size of one execution -/

theorem lt_guard {env : Env} {x : Expr} {p : Nat} (hp : p < W) {d : Bool}
    (hg : decide ((Expr.op2 .lt x (.lit p)).eval env ≠ 0) = d) :
    decide ((x.eval env).toNat < p) = d := by
  have hg' : decide ((x.eval env).ltCheck (Nat.toU256 p) ≠ 0) = d := hg
  rwa [ltCheck_ne_zero, lit_toNat, Nat.mod_eq_of_lt hp] at hg'

theorem expGuards_cont {env : Env} {σ : SymState} {x : Expr} {n : Nat} (hn : n ≤ 32) {k : Tree}
    (hk : byteLen (x.eval env).toNat = n → Cont env σ k) : Cont env σ (expGuards x n k) := by
  have hx := U256.toNat_lt (x.eval env)
  have lo : (x.eval env).toNat < 256 ^ n → Cont env σ
      (if n = 0 then k else .guard (.op2 .lt x (.lit (256 ^ (n - 1)))) false k) := by
    intro hup
    split
    · rename_i h0
      subst h0
      exact hk (byteLen_go_of_bounds 0 32 _ (Nat.zero_le _) hup (Or.inl rfl))
    · rename_i h0
      refine guard_cont fun hg => hk ?_
      have hp : 256 ^ (n - 1) < W :=
        Nat.pow_lt_pow_right (a := 256) (by decide) (show n - 1 < 32 by omega)
      have := lt_guard hp hg
      exact byteLen_go_of_bounds n 32 _ hn hup (Or.inr (Nat.le_of_not_lt (of_decide_eq_false this)))
  dsimp only [expGuards]
  by_cases h32 : n < 32
  · rw [if_pos h32]
    refine guard_cont fun hg => lo ?_
    have hp : 256 ^ n < W := Nat.pow_lt_pow_right (a := 256) (by decide) h32
    exact of_decide_eq_true (lt_guard hp hg)
  · rw [if_neg h32]
    have : n = 32 := by omega
    subst this
    exact lo hx

/-- A tree that runs as one that describes the run describes it. -/
theorem Cont.of_run_eq {env : Env} {σ : SymState} {t t' : Tree} (h : Cont env σ t)
    (e : ∀ s, t'.run env s = t.run env s) : Cont env σ t' :=
  fun s hm => (e (strip s)) ▸ h s hm

/-- The charge of `EXP` over the word `byteLenE 32 x` (`growR` with no memory range) runs as the
charge for the exponent's significant bytes. -/
theorem growR_exp_run (env : Env) (x : Expr) (sz : Size) (k : Tree) (s : Frame.State) :
    (Tree.growR Gas.exp 0 Gas.expByte (byteLenE 32 x) sz [] k).run env s =
      (Tree.charge (expCharge (byteLen (x.eval env).toNat)) k).run env s := by
  simp only [Tree.run, byteLenE_eval32, expCosts, List.map_nil, memorySizeAfterAccesses, Nat.sub_self,
    Nat.zero_mul, Nat.add_zero, expCharge]
  rfl

/-! ## One instruction -/

theorem plainStep_cont {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx) {ev : Option Steps}
    {σ σ' : SymState} {op : PlainOp} {node : Tree → Tree}
    (h : plainStep cfg ev σ op = .ok (node, σ'))
    (hat : PlainOp.At env.ctx.code σ.pc op) (hlen : σ.stack.length ≤ 1024)
    {k : Tree} (hk : Cont env σ' k) : Cont env σ (node k) := by
  unfold plainStep at h
  dsimp only at h
  split at h
  · split at h
    · rename_i a rest heq
      cases h
      exact (pop_lifts hat heq hlen).cont hk
    · cases h
  · rename_i n
    split at h
    · rename_i x hx
      split at h
      · rename_i hroom
        cases h
        refine (shuffle_lifts (sh := .dup n.val)
          (σ' := { σ with pc := σ.pc + 1, stack := x :: σ.stack }) hat rfl ?_ (Or.inl hroom) rfl rfl rfl rfl rfl
          (by simp; omega)).cont hk
        show ((σ.stack.map (Expr.eval env))[n.val]?).map (· :: σ.stack.map (Expr.eval env)) = _
        rw [List.getElem?_map, hx]
        rfl
      · cases h
    · cases h
  · rename_i n
    split at h
    · rename_i stack hsw
      cases h
      refine (shuffle_lifts (sh := .swap n.val)
        (σ' := { σ with pc := σ.pc + 1, stack := stack }) hat rfl ?_ (Or.inr rfl) rfl rfl rfl rfl rfl
        (by rw [List.swap_length hsw]; exact hlen)).cont hk
      show List.swap (σ.stack.map (Expr.eval env)) n.val = _
      rw [List.swap_map, hsw]
      rfl
    · cases h
  · split at h
    · rename_i off rest heq
      cases h
      exact (cdl_lifts hcfg hat heq hlen).cont hk
    · cases h
  · split at h
    · rename_i off rest heq
      cases h
      exact (mload_lifts hat heq hlen).cont hk
    · cases h
  · split at h
    · rename_i off x rest heq
      cases h
      exact (mstore_lifts hat heq hlen).cont hk
    · cases h
  · split at h
    · rename_i off len rest heq
      cases h
      exact (keccak_lifts hat heq hlen).cont hk
    · rename_i off len rest _ heq
      cases h
      exact (keccakR_lifts hat heq hlen).cont hk
    · cases h
  · split at h
    · rename_i off x rest heq
      cases h
      exact (mstore8_lifts hat heq hlen).cont hk
    · cases h
  · split at h
    · rename_i d o n rest heq
      cases h
      exact (calldatacopy_lifts hat heq hlen).cont hk
    · rename_i d o n rest _ heq
      cases h
      exact (calldatacopyR_lifts hat heq hlen).cont hk
    · cases h
  · split at h
    · rename_i d o n rest heq
      split at h
      · rename_i c hc
        cases h
        exact (codecopy_lifts (hcfg.code c hc) hat heq hlen).cont hk
      · cases h
        exact (codecopyR_lifts hat heq hlen).cont hk
    · rename_i d o n rest _ heq
      cases h
      exact (codecopyR_lifts hat heq hlen).cont hk
    · cases h
  · split at h
    · rename_i a d o n rest heq
      cases h
      exact extcopy_cont hat heq hk
    · rename_i a d o n rest _ heq
      cases h
      exact extcopyR_cont hat heq hk
    · cases h
  · split at h
    · rename_i d o n rest heq
      split at h
      · rename_i j hj
        cases h
        exact (returndatacopy_lifts hj hat heq hlen).cont hk
      · cases h
    · rename_i d o n rest _ heq
      split at h
      · rename_i j hj
        cases h
        exact (returndatacopyR_lifts hj hat heq hlen).cont hk
      · cases h
    · cases h
  · split at h
    · rename_i d s n rest heq
      split at h
      · cases h
      · rename_i hmiss
        cases h
        exact (mcopy_lifts hat (Cfg.avail hcfg hmiss) heq hlen).cont hk
    · rename_i d s n rest _ heq
      split at h
      · cases h
      · rename_i hmiss
        cases h
        exact (mcopyR_lifts hat (Cfg.avail hcfg hmiss) heq hlen).cont hk
    · cases h
  · split at h
    · rename_i kx rest heq
      split at h
      · rename_i hcl
        cases h
        have hr : rest.length + 1 ≤ 1024 := by rw [heq] at hlen; simpa using hlen
        exact eff_cont (n := 1) (m := 1) (read_local (op := .sload) rfl rfl) hat
          (args := [kx]) (rest := rest) heq rfl hr hk
      · rename_i hcl
        cases h
        exact sload_cont hat heq hlen (by simpa using hcl) hk
    · cases h
  · split at h
    · rename_i kx vx rest heq
      cases h
      exact sstore_cont hat heq hlen hk
    · cases h
  · rename_i n
    split at h
    · rename_i off len more heq
      split at h
      · rename_i topics rest ht
        cases h
        exact log_cont hat heq hlen ht hk
      · cases h
    · rename_i off len more _ heq
      split at h
      · rename_i topics rest ht
        cases h
        exact logR_cont hat heq hlen ht hk
      · cases h
    · cases h
  · split at h
    · rename_i a x rest heq
      split at h
      · cases h
        exact (exp_lifts hcfg hat heq hlen (by rw [Expr.eval, lit_toNat])).cont hk
      · cases h
        exact expGuards_cont (byteLen_go_le 32 _) fun hn => (exp_lifts hcfg hat heq hlen hn).cont hk
      · cases h
        exact Cont.of_run_eq ((exp_lifts hcfg hat heq hlen rfl).cont hk) (growR_exp_run env _ _ _)
    · cases h
  · split at h
    · rename_i m hms
      split at h
      · rename_i hroom
        cases h
        exact (msize_lifts hms hat hroom).cont hk
      · cases h
    · cases h
  · split at h
    · rename_i hroom
      cases h
      exact (pc_lifts hat hroom).cont hk
    · cases h
  · rename_i op _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    split at h
    · rename_i n m hspec
      split at h
      · rename_i args rest htake
        split at h
        · rename_i hroom
          cases h
          obtain ⟨hσ, hn⟩ := takeN_spec _ _ _ _ htake
          exact eff_cont (effSpec_local hspec) hat hσ hn hroom hk
        · cases h
      · cases h
    · split at h
      · rename_i o ho
        have e := Op2.ofPlain_spec ho
        subst e
        split at h
        · rename_i a b rest heq
          split at h
          · cases h
          · rename_i hav
            cases h
            exact (op2_lifts hcfg (Op2.ofPlain_ne_exp ho) hat hav heq hlen).cont hk
        · cases h
      · rename_i o ho
        have e := Op1.ofPlain_spec ho
        subst e
        split at h
        · rename_i a rest heq
          split at h
          · cases h
          · rename_i hav
            cases h
            exact (op1_lifts hcfg hat hav heq hlen).cont hk
        · cases h
      · rename_i o ho
        have e := Op3.ofPlain_spec ho
        subst e
        split at h
        · rename_i a b c rest heq
          cases h
          exact (op3_lifts hat heq hlen).cont hk
        · cases h
      · rename_i e he
        have e' := EnvOp.ofPlain_spec he
        subst e'
        split at h
        · cases h
        · rename_i hav
          split at h
          · rename_i hroom
            cases h
            exact (env_lifts hcfg hat hav hroom).cont hk
          · cases h
      · cases h

theorem haltStep_cont {env : Env} {σ : SymState} {l : HaltOp} {t : Tree}
    (h : haltStep σ l = .ok t) (hat : HaltOp.At env.ctx.code σ.pc l) : Cont env σ t := by
  unfold haltStep at h
  dsimp only at h
  split at h
  · cases h; exact stop_cont hat
  · split at h
    · rename_i off len rest heq
      cases h
      exact return_cont hat heq
    · rename_i off len rest _ heq
      cases h
      exact returnR_cont hat heq
    · cases h
  · split at h
    · rename_i off len rest heq
      cases h
      exact revert_cont hat heq
    · rename_i off len rest _ heq
      cases h
      exact revertR_cont hat heq
    · cases h
  · split at h
    · rename_i x rest heq
      cases h
      exact selfdestruct_cont hat heq
    · cases h

/-- What `lift` needs of its decoder and its jump test. -/
structure Reads (code : ByteArray) (getOp : Nat → Option Op) (jumpOk : Nat → Bool) : Prop where
  getOp : ∀ pc, getOp pc = code.getOp pc
  jump : ∀ d, jumpOk d = true → Jaune.jumpable code d = true

theorem Except.map_eq_ok {ε α β : Type} {f : α → β} {x : Except ε α} {b : β}
    (h : x.map f = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, by cases h; rfl⟩

theorem Match.withObs {env : Env} {σ : SymState} {s : Frame.State} (h : Match env σ s) (n : Nat) :
    Match env { σ with obs := n } s :=
  ⟨h.stack, h.len, h.mem, h.size, h.aligned, h.store, h.rd⟩

/-- **Sharing a subterm.** The guard `share` adds makes the observation the word it replaces, so a
state after `share` is the state before it wherever the guard holds. -/
theorem share_cont {env : Env} {ev : Option Steps} {n : Nat} {σ σ'' : SymState} {h : Tree → Tree}
    (hs : share ev n σ = (h, σ'')) {k : Tree} (hk : Cont env σ'' k) : Cont env σ (h k) := by
  unfold share at hs
  split at hs
  · cases hs; exact hk
  · rename_i e rest hst
    split at hs
    · cases hs; exact fun s hm => hk s (hm.withObs _)
    · cases hs
      refine guard_cont fun hg s hm => hk s ⟨?_, ?_, hm.mem, hm.size, hm.aligned, hm.store, hm.rd⟩
      · have he : env.obs n = e.eval env := eqCheck_ne_zero hg
        rw [hm.stack, hst]
        simp only [List.map_cons, Expr.eval, he]
      · have := hm.len
        rw [hst] at this
        simpa using this
  · cases hs; exact fun s hm => hk s (hm.withObs _)

theorem wrap_eq_ok {f : Tree → Tree} {r : Except Stuck Tree} {t : Tree} (h : wrap f r = .ok t) :
    ∃ a, r = .ok a ∧ f a = t := by
  cases r with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, by cases h; rfl⟩

theorem wrap_eq_error {f : Tree → Tree} {r : Except Stuck Tree} {st : Stuck} (h : wrap f r = .error st) :
    ∃ e, r = .error e ∧ st = { e with pre := f ∘ e.pre } := by
  cases r with
  | error e => exact ⟨e, rfl, by cases h; rfl⟩
  | ok _ => cases h

theorem andThen_ok {ev : Option Steps} {n : Nat} {σ' : SymState} {k : SymState → Except Stuck Tree}
    {f : Tree → Tree} {t : Tree} (h : andThen ev n σ' k f = .ok t) :
    ∃ g σ'' t', share ev n σ' = (g, σ'') ∧ k σ'' = .ok t' ∧ f (g t') = t := by
  unfold andThen at h
  obtain ⟨t', ht', rfl⟩ := wrap_eq_ok h
  exact ⟨_, _, t', rfl, ht', rfl⟩

theorem andThen_error {ev : Option Steps} {n : Nat} {σ' : SymState} {k : SymState → Except Stuck Tree}
    {f : Tree → Tree} {st : Stuck} (h : andThen ev n σ' k f = .error st) :
    ∃ g σ'' e, share ev n σ' = (g, σ'') ∧ k σ'' = .error e ∧ st = { e with pre := (f ∘ g) ∘ e.pre } := by
  unfold andThen at h
  obtain ⟨e, he, rfl⟩ := wrap_eq_error h
  exact ⟨_, _, e, rfl, he, rfl⟩

/-- **The lifted tree agrees with the frame's run.** Whatever `lift` returns, from any symbolic
state, in either mode: for every environment whose call context has the lifted code (`Reads`)
and satisfies the configuration (`Cfg.Holds`), every frame state that matches the symbolic state
runs as the tree does wherever the tree is not `off`. Who discharges the hypotheses: `Reads` by
`Code.getOp_eq` and `Code.jumpable` for a code table, `Cfg.Holds` by the caller's facts about the
call data and the fork. Nothing is assumed of `ev`. -/
theorem lift_cont {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx)
    {getOp : Nat → Option Op} {jumpOk : Nat → Bool} (hc : Reads env.ctx.code getOp jumpOk)
    (ev : Option Steps) :
    ∀ (fuel : Nat) (σ : SymState) (t : Tree), lift cfg getOp jumpOk ev fuel σ = .ok t →
      Cont env σ t := by
  intro fuel
  induction fuel with
  | zero => intro σ t h; cases h
  | succ fuel ih =>
    intro σ t h
    refine Cont.of_len fun hlen => ?_
    simp only [lift] at h
    cases hop : getOp σ.pc with
    | none =>
      rw [hop] at h
      cases h
      exact invalid_cont ((hc.getOp σ.pc).symm.trans hop)
    | some o =>
      rw [hop] at h
      have hat : env.ctx.code.getOp σ.pc = some o := (hc.getOp σ.pc).symm.trans hop
      rcases o with l | n | j
      · simp only at h
        cases hcc : conc ev (haltLits l) σ with
        | mk g σ₁ =>
          rw [hcc] at h
          simp only at h
          obtain ⟨t', ht', rfl⟩ := wrap_eq_ok h
          obtain ⟨hpc, _⟩ := conc_at hcc
          exact (conc_cont _ σ hcc).2 _ (haltStep_cont ht' (by rw [hpc]; exact hat))
      · cases n with
        | plain op =>
          simp only at h
          cases hcc : conc ev (plainLits op) σ with
          | mk g σ₁ =>
            rw [hcc] at h
            simp only at h
            obtain ⟨hpc, hl⟩ := conc_at hcc
            split at h
            · rename_i node σ' hp
              obtain ⟨_, _, t', hs, ht', rfl⟩ := andThen_ok h
              exact (conc_cont _ σ hcc).2 _
                (plainStep_cont hcfg hp (by rw [hpc]; exact hat) (by rw [hl]; exact hlen) (share_cont hs (ih _ t' ht')))
            · cases h
        | push bs le =>
          simp only at h
          split at h
          · cases h
          · rename_i hok
            split at h
            · rename_i hroom
              obtain ⟨_, _, t', hs, ht', rfl⟩ := andThen_ok h
              exact (push_lifts hcfg hat hok hroom).cont (share_cont hs (ih _ t' ht'))
            · cases h
        | message x =>
          simp only at h
          cases hx : callArity x with
          | none =>
            rw [hx] at h
            simp only at h
            cases hy : createArity x with
            | none => rw [hy] at h; cases h
            | some m =>
              rw [hy] at h
              simp only at h
              cases hcc : conc ev [1, 2] σ with
              | mk g σ₁ =>
                rw [hcc] at h
                simp only at h
                obtain ⟨hpc, _⟩ := conc_at hcc
                split at h
                · rename_i node σ' hp
                  obtain ⟨_, _, t', hs, ht', rfl⟩ := andThen_ok h
                  exact (conc_cont _ σ hcc).2 _
                    (createStep_cont hy hp (by rw [hpc]; exact hat) (share_cont hs (ih _ t' ht')))
                · cases h
          | some m =>
            rw [hx] at h
            simp only at h
            cases hcc : conc ev [m - 4, m - 3, m - 2, m - 1] σ with
            | mk g σ₁ =>
              rw [hcc] at h
              simp only at h
              obtain ⟨hpc, _⟩ := conc_at hcc
              split at h
              · rename_i node σ' hp
                obtain ⟨_, _, t', hs, ht', rfl⟩ := andThen_ok h
                exact (conc_cont _ σ hcc).2 _
                  (callStep_cont hx hp (by rw [hpc]; exact hat) (share_cont hs (ih _ t' ht')))
              · cases h
        | dupn _ => cases h
        | swapn _ => cases h
        | exchange _ => cases h
      · cases j with
        | jumpdest =>
          simp only at h
          obtain ⟨_, _, t', hs, ht', rfl⟩ := andThen_ok h
          exact jumpdest_cont hat (share_cont hs (ih _ t' ht'))
        | jump =>
          simp only at h
          split at h
          · rename_i dx rest heq
            split at h
            · rename_i g d hl
              split at h
              · rename_i hj
                obtain ⟨_, _, t', hs, ht', rfl⟩ := andThen_ok h
                exact litOf_cont hl fun hd =>
                  jump_cont hat heq hlen hd (hc.jump _ hj) (share_cont hs (ih _ t' ht'))
              · cases h
            · cases h
          · cases h
        | jumpi =>
          simp only at h
          split at h
          · rename_i dx c rest heq
            split at h
            · rename_i ht
              obtain ⟨_, _, t', hs, ht', rfl⟩ := andThen_ok h
              exact guardCond_cont ht fun hb =>
                jumpi_cont hat heq hlen hb (d := 0) (fun h => by cases h) (share_cont hs (ih _ t' ht'))
            · rename_i ht
              split at h
              · rename_i g d hl
                split at h
                · rename_i hj
                  obtain ⟨_, _, t', hs, ht', rfl⟩ := andThen_ok h
                  exact guardCond_cont ht fun hb => litOf_cont hl fun hd =>
                    jumpi_cont hat heq hlen hb (fun _ => ⟨hd, hc.jump _ hj⟩) (share_cont hs (ih _ t' ht'))
                · cases h
              · cases h
            · rename_i ht
              split at h
              · rename_i d
                split at h
                · rename_i hj
                  split at h
                  · rename_i nz z hnz hz
                    cases h
                    obtain ⟨_, _, t₁, hs₁, ht₁, rfl⟩ := andThen_ok hnz
                    obtain ⟨_, _, t₂, hs₂, ht₂, rfl⟩ := andThen_ok hz
                    exact jumpi_branch_cont hat heq hlen (hc.jump _ hj) (share_cont hs₁ (ih _ t₁ ht₁))
                      (share_cont hs₂ (ih _ t₂ ht₂))
                  · cases h
                  · cases h
                · cases h
              · cases h
          · cases h

/-! ## Where the lifter stops -/

theorem plainStep_stuck {cfg : Cfg} {ev : Option Steps} {σ : SymState} {op : PlainOp} {e : Stuck}
    (h : plainStep cfg ev σ op = .error e) : e.state = σ ∧ e.pre = id := by
  unfold plainStep at h
  dsimp only at h
  split at h <;> (repeat' split at h) <;> (try cases h) <;> exact ⟨rfl, rfl⟩

theorem callStep_stuck {ev : Option Steps} {σ : SymState} {op : MessageOp} {m : Nat} {e : Stuck}
    (h : callStep ev σ op m = .error e) : e.state = σ ∧ e.pre = id := by
  unfold callStep at h
  dsimp only at h
  split at h <;> (repeat' split at h) <;> (try cases h) <;> exact ⟨rfl, rfl⟩

theorem createStep_stuck {σ : SymState} {op : MessageOp} {m : Nat} {e : Stuck}
    (h : createStep σ op m = .error e) : e.state = σ ∧ e.pre = id := by
  unfold createStep at h
  dsimp only at h
  split at h <;> (repeat' split at h) <;> (try cases h) <;> exact ⟨rfl, rfl⟩

theorem haltStep_stuck {σ : SymState} {l : HaltOp} {e : Stuck}
    (h : haltStep σ l = .error e) : e.state = σ ∧ e.pre = id := by
  unfold haltStep at h
  dsimp only at h
  split at h <;> (repeat' split at h) <;> (try cases h) <;> exact ⟨rfl, rfl⟩

/-- **The tree lifted before a stop.** Where `lift` stops, in either mode and from any symbolic
state, the tree it lifted until there (`Stuck.pre`) agrees with the frame's run from where it
started, with any tree in place of the rest that agrees with the run from the symbolic state at
the stop (`Stuck.state`). Who discharges the hypotheses: `Reads` and `Cfg.Holds` as for
`lift_cont`; the tree `k` from the stop by `lift_cont` or `lift_stuck` for a lift from
`Stuck.state` (so stretches lifted one after another compose), or by any other statement about
the run from there. -/
theorem lift_stuck {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx)
    {getOp : Nat → Option Op} {jumpOk : Nat → Bool} (hc : Reads env.ctx.code getOp jumpOk)
    (ev : Option Steps) :
    ∀ (fuel : Nat) (σ : SymState) (st : Stuck), lift cfg getOp jumpOk ev fuel σ = .error st →
      ∀ k, Cont env st.state k → Cont env σ (st.pre k) := by
  intro fuel
  induction fuel with
  | zero => intro σ st h k hk; cases h; exact hk
  | succ fuel ih =>
    intro σ st h k hk
    refine Cont.of_len fun hlen => ?_
    simp only [lift] at h
    cases hop : getOp σ.pc with
    | none => rw [hop] at h; cases h
    | some o =>
      rw [hop] at h
      have hat : env.ctx.code.getOp σ.pc = some o := (hc.getOp σ.pc).symm.trans hop
      rcases o with l | n | j
      · simp only at h
        cases hcc : conc ev (haltLits l) σ with
        | mk g σ₁ =>
          rw [hcc] at h
          simp only at h
          obtain ⟨e, he, rfl⟩ := wrap_eq_error h
          obtain ⟨hs, hp⟩ := haltStep_stuck he
          subst hs
          exact (conc_cont _ _ hcc).2 _ (by rw [hp]; exact hk)
      · cases n with
        | plain op =>
          simp only at h
          cases hcc : conc ev (plainLits op) σ with
          | mk g σ₁ =>
            rw [hcc] at h
            simp only at h
            obtain ⟨hpc, hl⟩ := conc_at hcc
            split at h
            · rename_i node σ' hp
              obtain ⟨_, _, e, hs, he, rfl⟩ := andThen_error h
              exact (conc_cont _ σ hcc).2 _
                (plainStep_cont hcfg hp (by rw [hpc]; exact hat) (by rw [hl]; exact hlen)
                  (share_cont hs (ih _ e he k hk)))
            · rename_i e hp
              obtain ⟨e', he', rfl⟩ := wrap_eq_error h
              cases he'
              obtain ⟨hs, hpre⟩ := plainStep_stuck hp
              subst hs
              exact (conc_cont _ _ hcc).2 _ (by rw [hpre]; exact hk)
        | push bs le =>
          simp only at h
          split at h
          · cases h; exact hk
          · rename_i hok
            split at h
            · rename_i hroom
              obtain ⟨_, _, e, hs, he, rfl⟩ := andThen_error h
              exact (push_lifts hcfg hat hok hroom).cont (share_cont hs (ih _ e he k hk))
            · cases h; exact hk
        | message x =>
          simp only at h
          cases hx : callArity x with
          | none =>
            rw [hx] at h
            simp only at h
            cases hy : createArity x with
            | none => rw [hy] at h; cases h; exact hk
            | some m =>
              rw [hy] at h
              simp only at h
              cases hcc : conc ev [1, 2] σ with
              | mk g σ₁ =>
                rw [hcc] at h
                simp only at h
                obtain ⟨hpc, _⟩ := conc_at hcc
                split at h
                · rename_i node σ' hp
                  obtain ⟨_, _, e, hs, he, rfl⟩ := andThen_error h
                  exact (conc_cont _ σ hcc).2 _
                    (createStep_cont hy hp (by rw [hpc]; exact hat) (share_cont hs (ih _ e he k hk)))
                · rename_i e hp
                  obtain ⟨e', he', rfl⟩ := wrap_eq_error h
                  cases he'
                  obtain ⟨hs, hpre⟩ := createStep_stuck hp
                  subst hs
                  exact (conc_cont _ _ hcc).2 _ (by rw [hpre]; exact hk)
          | some m =>
            rw [hx] at h
            simp only at h
            cases hcc : conc ev [m - 4, m - 3, m - 2, m - 1] σ with
            | mk g σ₁ =>
              rw [hcc] at h
              simp only at h
              obtain ⟨hpc, _⟩ := conc_at hcc
              split at h
              · rename_i node σ' hp
                obtain ⟨_, _, e, hs, he, rfl⟩ := andThen_error h
                exact (conc_cont _ σ hcc).2 _
                  (callStep_cont hx hp (by rw [hpc]; exact hat) (share_cont hs (ih _ e he k hk)))
              · rename_i e hp
                obtain ⟨e', he', rfl⟩ := wrap_eq_error h
                cases he'
                obtain ⟨hs, hpre⟩ := callStep_stuck hp
                subst hs
                exact (conc_cont _ _ hcc).2 _ (by rw [hpre]; exact hk)
        | dupn _ => cases h; exact hk
        | swapn _ => cases h; exact hk
        | exchange _ => cases h; exact hk
      · cases j with
        | jumpdest =>
          simp only at h
          obtain ⟨_, _, e, hs, he, rfl⟩ := andThen_error h
          exact jumpdest_cont hat (share_cont hs (ih _ e he k hk))
        | jump =>
          simp only at h
          split at h
          · rename_i dx rest heq
            split at h
            · rename_i g d hl
              split at h
              · rename_i hj
                obtain ⟨_, _, e, hs, he, rfl⟩ := andThen_error h
                exact litOf_cont hl fun hd =>
                  jump_cont hat heq hlen hd (hc.jump _ hj) (share_cont hs (ih _ e he k hk))
              · cases h; exact hk
            · cases h; exact hk
          · cases h; exact hk
        | jumpi =>
          simp only at h
          split at h
          · rename_i dx c rest heq
            split at h
            · rename_i ht
              obtain ⟨_, _, e, hs, he, rfl⟩ := andThen_error h
              exact guardCond_cont ht fun hb =>
                jumpi_cont hat heq hlen hb (d := 0) (fun h => by cases h) (share_cont hs (ih _ e he k hk))
            · rename_i ht
              split at h
              · rename_i g d hl
                split at h
                · rename_i hj
                  obtain ⟨_, _, e, hs, he, rfl⟩ := andThen_error h
                  exact guardCond_cont ht fun hb => litOf_cont hl fun hd =>
                    jumpi_cont hat heq hlen hb (fun _ => ⟨hd, hc.jump _ hj⟩) (share_cont hs (ih _ e he k hk))
                · cases h; exact hk
              · cases h; exact hk
            · rename_i ht
              split at h
              · rename_i d
                split at h
                · rename_i hj
                  split at h
                  · cases h
                  · rename_i e _ hnz
                    obtain ⟨e', he', rfl⟩ := wrap_eq_error h
                    cases he'
                    obtain ⟨_, _, e₀, hs, he₀, rfl⟩ := andThen_error hnz
                    exact guard_cont fun hb =>
                      jumpi_cont hat heq hlen hb (fun _ => ⟨rfl, hc.jump _ hj⟩) (share_cont hs (ih _ e₀ he₀ k hk))
                  · rename_i _ e _ hz
                    obtain ⟨e', he', rfl⟩ := wrap_eq_error h
                    cases he'
                    obtain ⟨_, _, e₀, hs, he₀, rfl⟩ := andThen_error hz
                    exact guard_cont fun hb =>
                      jumpi_cont hat heq hlen hb (d := 0) (fun h => by cases h) (share_cont hs (ih _ e₀ he₀ k hk))
                · cases h; exact hk
              · cases h; exact hk
          · cases h; exact hk

theorem exec_cont {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx)
    {getOp : Nat → Option Op} {jumpOk : Nat → Bool} (hc : Reads env.ctx.code getOp jumpOk)
    (fuel : Nat) (σ : SymState) (t : Tree) (h : exec cfg getOp jumpOk fuel σ = .ok t) :
    Cont env σ t :=
  lift_cont hcfg hc none fuel σ t h

theorem trace_cont {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx)
    {getOp : Nat → Option Op} {jumpOk : Nat → Bool} (hc : Reads env.ctx.code getOp jumpOk)
    (ev : Steps) (fuel : Nat) (σ : SymState) (t : Tree)
    (h : trace cfg getOp jumpOk ev fuel σ = .ok t) : Cont env σ t :=
  lift_cont hcfg hc (some ev) fuel σ t h

/-! ## Closed trees -/

/-- **A tree without guards and observations is never `off`.** -/
theorem Tree.run_ne_off (env : Env) : ∀ (t : Tree), t.closed = true → ∀ e, t.run env e ≠ .off := by
  intro t
  induction t with
  | charge n k ih =>
    intro hc e
    simp only [Tree.run]
    split
    · exact ih hc _
    · exact fun h => by cases h
  | grow n sz rs k ih =>
    intro hc e
    simp only [Tree.run]
    split
    · exact ih hc _
    · exact fun h => by cases h
  | sload key k ih =>
    intro hc e
    simp only [Tree.run]
    split
    · exact ih hc _
    · exact fun h => by cases h
  | sstore key v k ih =>
    intro hc e
    simp only [Tree.run]
    split
    · exact ih hc _
    · exact fun h => by cases h
  | log ts d k ih =>
    intro hc e
    simp only [Tree.run]
    split
    · exact fun h => by cases h
    · exact ih hc _
  | branch c nz z ihnz ihz =>
    intro hc e
    simp only [Tree.closed, Bool.and_eq_true] at hc
    simp only [Tree.run]
    split
    · exact ihz hc.2 _
    · exact ihnz hc.1 _
  | guard _ _ _ _ => intro hc; cases hc
  | eff _ _ _ _ _ => intro hc; cases hc
  | extcopy _ _ _ _ _ => intro hc; cases hc
  | call _ _ _ _ _ _ _ _ => intro hc; cases hc
  | ret _ _ => intro _ _ h; cases h
  | revert _ _ => intro _ _ h; cases h
  | stop => intro _ _ h; cases h
  | selfdestruct _ _ => intro hc; cases hc
  | invalid => intro _ _ h; cases h
  | growR n w b len sz rs k ih =>
    intro hc e
    simp only [Tree.run]
    split
    · exact ih hc _
    · exact fun h => by cases h
  | logR ts h x l k ih =>
    intro hc e
    simp only [Tree.run]
    split
    · exact fun h => by cases h
    · exact ih hc _
  | callR _ _ _ _ _ _ _ => intro hc; cases hc
  | retR _ _ _ => intro _ _ h; cases h
  | revertR _ _ _ => intro _ _ h; cases h

/-- On a closed tree, `Cont` is an equality. -/
theorem Cont.eq {env : Env} {σ : SymState} {t : Tree} (h : Cont env σ t) (hcl : t.closed = true)
    (s : Frame.State) (hm : Match env σ s) :
    Res.of (Frame.run ⟨σ.pc, env.ctx, s⟩) = t.run env (strip s) :=
  (h s hm).eq (Tree.run_ne_off env t hcl _)

/-- **A halting instruction's leaf is the frame's run.** Where the lifter turns the halting
instruction at `σ`'s program counter into the leaf `t`, on every frame state that is `σ` the leaf's
run is Jaune's run of the frame: `haltStep_cont`, and a halt leaf is never `off`. -/
theorem chargeMem_closed (n : Nat) (s : Size) (rs : List (Expr × Nat)) (k : Tree) :
    (chargeMem n s rs k).closed = k.closed := by
  unfold chargeMem
  cases s <;> (cases litRanges rs <;> rfl)

theorem haltStep_final {env : Env} {σ : SymState} {l : HaltOp} {t : Tree}
    (h : haltStep σ l = .ok t) (hat : HaltOp.At env.ctx.code σ.pc l) : Final env σ t := by
  intro s hm
  have hne : t.run env (strip s) ≠ .off := by
    unfold haltStep at h
    dsimp only at h
    split at h
    · cases h; apply Tree.run_ne_off; rfl
    all_goals (split at h <;> (try cases h))
    all_goals first
      | (apply Tree.run_ne_off; rfl)
      | (apply Tree.run_ne_off; rw [chargeMem_closed]; rfl)
      | (intro hc; exact Res.of_ne_off _ hc)
  exact ((haltStep_cont h hat s hm).eq hne).symm

theorem Lifted.ok {r : Except Stuck Tree} (h : Lifted r = true) :
    ∃ t, r = .ok t ∧ t.closed = true := by
  cases r with
  | error _ => cases h
  | ok t => exact ⟨t, rfl, h⟩

/-! ## A frame at its first instruction -/

/-- The recipient's storage in a frame state. -/
def storeOf (ctx : CallContext) (s : Frame.State) : U256 → U256 :=
  fun k => (Jaune.State.get s.world.state ctx.recipient).storage.get k

theorem match_entry (env : Env) (s : Frame.State) (hs : s.machine.stack = [])
    (hm : s.machine.memory = .empty) (hst : env.store = storeOf env.ctx s) :
    Match env .entry s := by
  refine ⟨hs, by decide, ?_, by rw [hm]; rfl, ⟨0, rfl⟩, fun _ k => by rw [show (SymState.entry).store = .init from rfl, Store.eval, hst]; rfl,
    fun _ h => by cases h⟩
  funext j
  rw [hm]
  rfl

/-- A frame at its first instruction, with an empty stack and empty memory, runs as the closed
tree `exec` lifted from the entry state, read against the recipient's storage at entry. -/
theorem run_entry {cfg : Cfg} {getOp : Nat → Option Op} {jumpOk : Nat → Bool} {fuel : Nat}
    {t : Tree} (h : exec cfg getOp jumpOk fuel .entry = .ok t) (hcl : t.closed = true)
    (ctx : CallContext) (hc : Reads ctx.code getOp jumpOk) (hcfg : cfg.Holds ctx)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty) :
    Res.of (Frame.run ⟨0, ctx, s⟩) = t.run { ctx, store := storeOf ctx s } (strip s) :=
  (exec_cont (env := { ctx, store := storeOf ctx s }) hcfg hc fuel .entry t h).eq hcl s
    (match_entry _ s hs hm rfl)

/-- **One execution from the first instruction.** A frame at its first instruction, with an empty
stack and empty memory, runs as the tree `trace` lifted from the entry state wherever that tree
describes the run, read against the recipient's storage at entry and any observations. -/
theorem trace_entry {cfg : Cfg} {getOp : Nat → Option Op} {jumpOk : Nat → Bool} {ev : Steps}
    {fuel : Nat} {t : Tree} (h : trace cfg getOp jumpOk ev fuel .entry = .ok t)
    (ctx : CallContext) (hc : Reads ctx.code getOp jumpOk) (hcfg : cfg.Holds ctx)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty)
    (obs : Nat → U256) :
    (Res.of (Frame.run ⟨0, ctx, s⟩)).Agrees (t.run { ctx, store := storeOf ctx s, obs } (strip s)) :=
  trace_cont (env := { ctx, store := storeOf ctx s, obs }) hcfg hc ev fuel .entry t h s
    (match_entry _ s hs hm rfl)

end Dreggference.Evm.Sym
