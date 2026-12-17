-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymStore

/-!
# The lifted tree is the frame's run

`exec_sound`: when `exec` lifts a tree from bytecode, then for every call context whose code
is those bytes (`getOp` is its decoder and `jumpOk` accepts only jump destinations), whose call
data and fork satisfy the lift's `Cfg`, and for every frame state that is the symbolic entry
state, `Jaune.Frame.run` from the lifted program counter has exactly the outcome of the tree:
the same success, revert or exceptional halt, the same returned bytes, and the same final
state apart from the stack and memory the frame discards.

`run_entry` specialises it to a call frame at its first instruction: empty stack and empty
memory, and the store of the tree is the recipient's storage at entry.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

theorem plainStep_cont {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx) {σ σ' : SymState}
    {op : PlainOp} {node : Tree → Tree} (h : plainStep cfg σ op = some (node, σ'))
    (hat : PlainOp.At env.ctx.code σ.pc op) (hlen : σ.stack.length ≤ 1024)
    {k : Tree} (hk : Cont env σ' k) : Cont env σ (node k) := by
  unfold plainStep at h
  split at h
  · split at h
    · rename_i a rest heq
      cases h
      exact pop_cont hat heq hlen hk
    · cases h
  · rename_i n
    split at h
    · rename_i x hx
      split at h
      · rename_i hroom
        cases h
        refine shuffle_cont (sh := .dup n.val)
          (σ' := { σ with pc := σ.pc + 1, stack := x :: σ.stack }) hat rfl ?_ (Or.inl hroom) rfl rfl rfl rfl
          (by simp; omega) hk
        show ((σ.stack.map (Expr.eval env))[n.val]?).map (· :: σ.stack.map (Expr.eval env)) = _
        rw [List.getElem?_map, hx]
        rfl
      · cases h
    · cases h
  · rename_i n
    split at h
    · rename_i stack hsw
      cases h
      refine shuffle_cont (sh := .swap n.val)
        (σ' := { σ with pc := σ.pc + 1, stack := stack }) hat rfl ?_ (Or.inr rfl) rfl rfl rfl rfl
        (by rw [List.swap_length hsw]; exact hlen) hk
      show List.swap (σ.stack.map (Expr.eval env)) n.val = _
      rw [List.swap_map, hsw]
      rfl
    · cases h
  · split at h
    · rename_i off rest heq
      cases h
      exact cdl_cont hcfg hat heq hlen hk
    · cases h
  · split at h
    · rename_i off rest heq
      split at h
      · rename_i x hx
        cases h
        exact mload_cont hat heq hlen hx hk
      · cases h
    · cases h
  · split at h
    · rename_i off x rest heq
      cases h
      exact mstore_cont hat heq hlen hk
    · cases h
  · split at h
    · rename_i off len rest heq
      split at h
      · rename_i ws hws
        cases h
        exact keccak_cont hat heq hlen hws hk
      · cases h
    · cases h
  · split at h
    · rename_i kx rest heq
      cases h
      exact sload_cont hat heq hlen hk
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
      · rename_i topics rest ws ht hws
        cases h
        exact log_cont hat heq hlen ht hws hk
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
        · rename_i hsh
          cases h
          exact op2_cont hcfg hat (by cases hs : o.isShift <;> cases hc : cfg.shifts <;> simp_all) heq hlen hk
      · cases h
    · rename_i _ o ho
      have e := Op1.ofPlain_spec ho
      subst e
      split at h
      · rename_i a rest heq
        cases h
        exact op1_cont hcfg hat heq hlen hk
      · cases h
    · rename_i _ _ e he
      have e' := EnvOp.ofPlain_spec he
      subst e'
      split at h
      · rename_i hroom
        cases h
        exact env_cont hcfg hat hroom hk
      · cases h
    · cases h

/-- What `exec` needs of its decoder and its jump test. -/
structure Reads (code : ByteArray) (getOp : Nat → Option Op) (jumpOk : Nat → Bool) : Prop where
  getOp : ∀ pc, getOp pc = code.getOp pc
  jump : ∀ d, jumpOk d = true → Jaune.jumpable code d = true

theorem exec_cont {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx)
    {getOp : Nat → Option Op} {jumpOk : Nat → Bool} (hc : Reads env.ctx.code getOp jumpOk) :
    ∀ (fuel : Nat) (σ : SymState) (t : Tree), exec cfg getOp jumpOk fuel σ = some t → Cont env σ t := by
  intro fuel
  induction fuel with
  | zero => intro σ t h; cases h
  | succ fuel ih =>
    intro σ t h
    intro s hm
    have hlen := hm.len
    revert s hm
    simp only [exec] at h
    cases hop : getOp σ.pc with
    | none =>
      rw [hop] at h
      cases h
      exact invalid_cont ((hc.getOp σ.pc).symm.trans hop)
    | some o =>
      rw [hop] at h
      have hat : env.ctx.code.getOp σ.pc = some o := (hc.getOp σ.pc).symm.trans hop
      rcases o with l | n | j
      · cases l with
        | stop => cases h; exact stop_cont hat
        | return_ =>
          simp only at h
          split at h
          · rename_i off len rest heq
            split at h
            · rename_i ws hws
              cases h
              exact return_cont hat heq hws
            · cases h
          · cases h
        | revert =>
          simp only at h
          split at h
          · rename_i off len rest heq
            split at h
            · rename_i ws hws
              cases h
              exact revert_cont hat heq hws
            · cases h
          · cases h
        | selfdestruct => cases h
      · cases n with
        | plain op =>
          simp only at h
          split at h
          · rename_i node σ' hp
            obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp h
            intro s hm
            exact plainStep_cont hcfg hp hat hm.len (ih σ' t' ht') s hm
          · cases h
        | push bs le =>
          simp only at h
          split at h
          · rename_i hok
            obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
            exact push_cont hcfg hat hok.1 hok.2 (ih _ t' ht')
          · cases h
        | message _ => cases h
        | dupn _ => cases h
        | swapn _ => cases h
        | exchange _ => cases h
      · cases j with
        | jumpdest =>
          simp only at h
          obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp h
          exact jumpdest_cont hat (ih _ t' ht')
        | jump =>
          simp only at h
          split at h
          · rename_i d rest heq
            split at h
            · rename_i hj
              obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp h
              intro s hm
              exact jump_cont hat heq hm.len (hc.jump _ hj) (ih _ t' ht') s hm
            · cases h
          · cases h
        | jumpi =>
          simp only at h
          split at h
          · rename_i d c rest heq
            split at h
            · rename_i h0
              obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp h
              intro s hm
              refine jumpi_lit_cont hat heq hm.len (fun hne => absurd h0 hne) ?_ s hm
              simp only [h0, ite_true]
              exact ih _ t' ht'
            · rename_i h0
              split at h
              · rename_i hj
                obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp h
                intro s hm
                refine jumpi_lit_cont hat heq hm.len (fun _ => hc.jump _ hj) ?_ s hm
                simp only [h0, ite_false]
                exact ih _ t' ht'
              · cases h
          · rename_i d c rest heq_ne heq
            split at h
            · rename_i hj
              split at h
              · rename_i nz z hnz hz
                cases h
                intro s hm
                exact jumpi_branch_cont hat heq hm.len (hc.jump _ hj) (ih _ nz hnz) (ih _ z hz) s hm
              · cases h
            · cases h
          · cases h

/-- The recipient's storage in a frame state. -/
def storeOf (ctx : CallContext) (s : Frame.State) : U256 → U256 :=
  fun k => (Jaune.State.get s.world.state ctx.recipient).storage.get k

/-- A frame at its first instruction, with an empty stack and empty memory, runs as the tree
lifted from the entry state, read against the recipient's storage at entry. -/
theorem run_entry {cfg : Cfg} {getOp : Nat → Option Op} {jumpOk : Nat → Bool} {fuel : Nat}
    {t : Tree} (h : exec cfg getOp jumpOk fuel .entry = some t)
    (ctx : CallContext) (hc : Reads ctx.code getOp jumpOk) (hcfg : cfg.Holds ctx)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty) :
    Res.of (Frame.run ⟨0, ctx, s⟩) = t.run ⟨ctx, storeOf ctx s⟩ (strip s) := by
  apply exec_cont (env := ⟨ctx, storeOf ctx s⟩) hcfg hc fuel .entry t h s
  refine ⟨hs, by decide, ?_, by rw [hm]; rfl, ⟨0, rfl⟩, fun _ => rfl⟩
  funext j
  rw [hm]
  rfl

end Dreggference.Evm.Sym
