-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvokeAsked
import SolanaLift.Layout.Invoked

/-!
# The accounts are given what the caller made of its copies

Before the callee runs, each account that is passed on gets the lamports, the data and the owner that are in the caller's copy, by the rules for the caller. `given_all`: afterwards the table has of each of them what the caller's memory
has (`Agrees`), and of all others what it had.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm
open SolanaLift.Vault hiding bytesAt
open Svm Svm.Sys SolanaLift.Layout SolanaLift.Refine SolanaLift.Path
open Cpi (exec Shape)

set_option autoImplicit false
attribute [local irreducible] near

/-- The table `U` is `T` but for the accounts in `K`. -/
structure But (K : Nat → Prop) (T U : TxnCtx) : Prop where
  keys : U.keys = T.keys
  stack : U.stack = T.stack
  size : U.accounts.size = T.accounts.size
  rest : ∀ k, ¬ K k → U.accounts[k]? = T.accounts[k]?

theorem But.refl (K : Nat → Prop) (T : TxnCtx) : But K T T := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
theorem But.trans {K : Nat → Prop} {T U V : TxnCtx} (h : But K T U) (g : But K U V) : But K T V := ⟨g.keys.trans h.keys, g.stack.trans h.stack, g.size.trans h.size, fun k n => (g.rest k n).trans (h.rest k n)⟩
theorem But.mono {K K' : Nat → Prop} {T U : TxnCtx} (h : But K T U) (w : ∀ k, K k → K' k) : But K' T U := ⟨h.keys, h.stack, h.size, fun k n => h.rest k fun c => n (w k c)⟩

theorem but_set {T : TxnCtx} {k : Nat} (d : Int) (y : Account) : But (· = k) T ({ T with resizeDelta := d }.setAccount k y) :=
  ⟨rfl, rfl, by simp [TxnCtx.setAccount], fun i n => TxnCtx.setAccount_get_ne _ _ n⟩

section
variable {T U : TxnCtx} {instr : InstrInfo} {i : Nat} {x : Account}

theorem set_lamports (hi : i < instr.accounts.size) (hx : T.accounts[idxOf instr i]? = some x) {n : Nat} (h : T.setLamports instr i n = .ok U) : But (· = idxOf instr i) T U ∧ U.accounts[idxOf instr i]? = some { x with lamports := n } := by
  refine ⟨?_, lamports_get hi hx h⟩
  have e := (TxnCtx.setLamports_ok (by rw [instrAcct_eq hi, hx]; rfl) h).2.2
  split at e
  · rw [e]; exact .refl _ _
  · rw [e]; exact but_set T.resizeDelta _

theorem set_data (hi : i < instr.accounts.size) (hx : T.accounts[idxOf instr i]? = some x) {d : ByteArray} (h : T.setDataFromSlice instr i d = .ok U) : But (· = idxOf instr i) T U ∧ U.accounts[idxOf instr i]? = some { x with data := d } := by
  have ia : T.instrAcct? instr i = some (idxOf instr i, x) := by rw [instrAcct_eq hi, hx]; rfl
  unfold TxnCtx.setDataFromSlice at h
  cases hc : T.canDataBeResized instr i d.size with
  | error e => rw [hc] at h; cases h
  | ok u =>
    rw [hc] at h
    simp only [Bind.bind, Except.bind, ia, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨but_set _ _, (set_get (T := { T with resizeDelta := T.resizeDelta + ((d.size : Int) - x.data.size) }) hx _).trans (ite_eq_left rfl)⟩

theorem set_owner (hi : i < instr.accounts.size) (hx : T.accounts[idxOf instr i]? = some x) {o : Pubkey} (h : T.setOwner instr i o = .ok U) : But (· = idxOf instr i) T U ∧ U.accounts[idxOf instr i]? = some { x with owner := o } := by
  have ia : T.instrAcct? instr i = some (idxOf instr i, x) := by rw [instrAcct_eq hi, hx]; rfl
  unfold TxnCtx.setOwner at h
  simp only [Bind.bind, Except.bind, ia, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i c; cases h; subst c; exact ⟨.refl _ _, hx⟩
  · cases h; exact ⟨but_set T.resizeDelta _, by rw [set_get hx, ite_eq_left rfl]⟩
end

/-! ## Runs that change the table alone -/

def Goes (s : SysState) (T : TxnCtx) {α : Type} (x : SysM α) (R : α → TxnCtx → Prop) : Prop := ∀ c a t', exec x (at_ s c T s.vm.mem) = (.ok a, t') → ∃ c' U, t' = at_ s c' U s.vm.mem ∧ R a U

namespace Goes
variable {s : SysState} {T : TxnCtx} {α β γ : Type} {R : α → TxnCtx → Prop} {Q : β → TxnCtx → Prop}

theorem pure {a : α} (h : R a T) : Goes s T (Pure.pure a : SysM α) R := fun c b t' e => by cases e; exact ⟨c, T, rfl, h⟩
theorem fail (e : SyscallErr) : Goes s T (Sys.fail e : SysM α) R := fun _ _ _ e => by cases e
theorem fail_bind (e : SyscallErr) (f : α → SysM β) : Goes s T ((Sys.fail e : SysM α) >>= f) Q := fun _ _ _ e => by cases e
theorem bind {x : SysM α} {f : α → SysM β} (h : Goes s T x R) (hf : ∀ a U, R a U → Goes s U (f a) Q) : Goes s T (x >>= f) Q := fun c b t' e => by
  obtain ⟨a, t₁, e1, e2⟩ := Cpi.Kept.ok_bind e
  obtain ⟨c', U, rfl, r⟩ := h c a t₁ e1
  exact hf a U r c' b t' e2
theorem ite {c : Prop} [Decidable c] {x y : SysM α} (h : c → Goes s T x R) (h' : ¬ c → Goes s T y R) : Goes s T (if c then x else y) R := by
  split
  · exact h ‹_›
  · exact h' ‹_›
theorem looks {x : SysM α} {r : α → Prop} (h : Gives (at_ s 0 T s.vm.mem) x r) : Goes s T x fun a U => r a ∧ U = T := fun c a t' e => by
  obtain ⟨⟨c', e'⟩, k⟩ := h c a t' e
  exact ⟨c', T, e', k, rfl⟩
theorem lift {F : TxnCtx → Except InstrError TxnCtx} {r : TxnCtx → Prop} (h : ∀ U, F T = .ok U → r U) : Goes s T (Sys.liftTxn F) fun _ => r := fun c a t' e => by
  rw [Moves.run_lift] at e
  cases hf : F T with
  | error x => rw [hf] at e; cases e
  | ok U => rw [hf] at e; cases e; exact ⟨c, U, rfl, h U hf⟩
theorem mono {x : SysM α} {R' : α → TxnCtx → Prop} (h : Goes s T x R) (w : ∀ a U, R a U → R' a U) : Goes s T x R' := fun c a t' e => by
  obtain ⟨c', U, e', r⟩ := h c a t' e; exact ⟨c', U, e', w a U r⟩
end Goes

/-- **The account `y` is as the caller has it** at the header `h`, with `n` bytes. -/
structure Agrees (m : Memory) (h n : Nat) (y : Account) : Prop where
  lam : Has m (h + 72) (Bytes.le 8 y.lamports) ∧ y.lamports < 2 ^ 64
  own : Has m (h + 40) y.owner.bytes
  data : Has m (h + 88) y.data ∧ y.data.size = n

/-- **One account.** -/
theorem given_one {instr : InstrInfo} {s : SysState} {T : TxnCtx} (ix : s.ctx.instr = instr) (older : s.ctx.features.active .virtual_address_space_adjustments = false) (o : One s.vm.mem) (L : Lower s.memCfg) {infos h orig ic j n : Nat} {w : Bool} {ca : CallerAccount}
    (C : Copy_ s.vm.mem s.memCfg infos h orig ic j w n ca) (hi : ic < instr.accounts.size) {x : Account} (hx : T.accounts[idxOf instr ic]? = some x) :
    Goes s T (Sys.updateCalleeAccount ca) fun _ U => But (· = idxOf instr ic) T U ∧ ∃ y, U.accounts[idxOf instr ic]? = some y ∧ Agrees s.vm.mem h n y ∧ y.executable = x.executable := by
  unfold Sys.updateCalleeAccount
  have sm := C.small
  refine .bind (.looks (r := fun e => e = { s.ctx with txn := T }) .getCtx) fun e V ⟨he, hV⟩ => ?_
  subst he; rw [hV]
  dsimp only
  simp only [ix, C.index, instrAcct_eq hi, hx, Option.map_some, older, ite_false, Bool.false_eq_true]
  -- Its owner.
  have own : ∀ (V : TxnCtx) (z : Account) (b : Bool), But (· = idxOf instr ic) T V → V.accounts[idxOf instr ic]? = some z → (Has s.vm.mem (h + 72) (Bytes.le 8 z.lamports) ∧ z.lamports < 2 ^ 64) → (Has s.vm.mem (h + 88) z.data ∧ z.data.size = n) → z.owner = x.owner → z.executable = x.executable →
      Goes s V (Sys.readPubkey ca.owner >>= fun owner => if x.owner ≠ owner then Sys.liftTxn (fun t => t.setOwner instr ic owner) >>= fun _ => Pure.pure true else Pure.pure b)
        fun _ U => But (· = idxOf instr ic) T U ∧ ∃ y, U.accounts[idxOf instr ic]? = some y ∧ Agrees s.vm.mem h n y ∧ y.executable = x.executable := fun V z b B hz hl hd ho hf => by
    refine .bind (.looks (r := fun k => Has s.vm.mem (h + 40) k.bytes) ?_) fun k W ⟨hk, hW⟩ => ?_
    · refine .bind (.readBytes _ _) fun b e => ?_
      subst e
      have h := (has_read o L (by omega) C.own (by decide)).1
      unfold Sys.pubkeyOf Pubkey.ofBytes?
      split
      · rename_i k hk
        split at hk
        · cases hk; exact .pure h
        · cases hk
      · exact .fail _
    · rw [hW]
      refine .ite (fun ne => .bind (.lift (r := fun U => But (· = idxOf instr ic) V U ∧ U.accounts[idxOf instr ic]? = some { z with owner := k }) fun U e => set_owner hi hz e) fun _ U ⟨g1, g2⟩ => .pure ⟨B.trans g1, _, g2, ⟨hl, hk, hd⟩, hf⟩) fun e => ?_
      have e := Decidable.not_not.1 e
      exact .pure ⟨B, z, hz, ⟨hl, by rw [ho, e]; exact hk, hd⟩, hf⟩
  -- Its data, and then its owner.
  have rest : ∀ (V : TxnCtx) (z : Account), But (· = idxOf instr ic) T V → V.accounts[idxOf instr ic]? = some z → (Has s.vm.mem (h + 72) (Bytes.le 8 z.lamports) ∧ z.lamports < 2 ^ 64) → z.data = x.data → z.owner = x.owner → z.executable = x.executable →
      Goes s V (Sys.readSerialized ca.data ca.serializedLen >>= fun bytes => Sys.getCtx >>= fun c => match c.txn.canDataBeResized instr ic ca.serializedLen with
        | .ok () => Sys.liftTxn (fun t => t.setDataFromSlice instr ic bytes) >>= fun _ => (Sys.readPubkey ca.owner >>= fun owner => if x.owner ≠ owner then Sys.liftTxn (fun t => t.setOwner instr ic owner) >>= fun _ => Pure.pure true else Pure.pure false)
        | .error e => if x.data ≠ bytes then (Sys.fail (.instr e) : SysM Unit) >>= fun _ => (Sys.readPubkey ca.owner >>= fun owner => if x.owner ≠ owner then Sys.liftTxn (fun t => t.setOwner instr ic owner) >>= fun _ => Pure.pure true else Pure.pure false)
          else (Sys.readPubkey ca.owner >>= fun owner => if x.owner ≠ owner then Sys.liftTxn (fun t => t.setOwner instr ic owner) >>= fun _ => Pure.pure true else Pure.pure false))
        fun _ U => But (· = idxOf instr ic) T U ∧ ∃ y, U.accounts[idxOf instr ic]? = some y ∧ Agrees s.vm.mem h n y ∧ y.executable = x.executable := fun V z B hz hl hd ho hf => by
    refine .bind (.looks (r := fun b => Has s.vm.mem (h + 88) b ∧ b.size = n) ?_) fun b W ⟨hb, hW⟩ => ?_
    · rw [C.size]
      rcases C.data with ⟨n0, e⟩ | ⟨pos, l, e, t⟩
      · rw [e]
        unfold Sys.readSerialized
        refine .pure ⟨fun i hi => ?_, Path.zeros_size _⟩
        rw [Path.zeros_size] at hi; omega
      · rw [e]
        unfold Sys.readSerialized
        obtain ⟨g, sz⟩ := has_read o L (by omega) t pos
        refine fun c a t' e => ?_
        cases e
        refine ⟨⟨c, rfl⟩, ?_⟩
        have z0 : ∀ y : ByteArray, y.size = n → y ++ Bytes.zeros (n - y.size) = y := fun y hy => by
          rw [hy, Nat.sub_self]; exact ByteArray.append_empty
        show Has _ _ ((s.vm.mem.bytes l.region).extract l.off (l.off + n) ++ Bytes.zeros (n - ((s.vm.mem.bytes l.region).extract l.off (l.off + n)).size)) ∧ ((s.vm.mem.bytes l.region).extract l.off (l.off + n) ++ Bytes.zeros (n - ((s.vm.mem.bytes l.region).extract l.off (l.off + n)).size)).size = n
        rw [z0 _ sz]
        exact ⟨g, sz⟩
    rw [hW]
    refine .bind (.looks (r := fun e => e = { s.ctx with txn := V }) .getCtx) fun e W ⟨he, hW⟩ => ?_
    subst he; rw [hW]
    dsimp only
    split
    · refine .bind (.lift (r := fun U => But (· = idxOf instr ic) V U ∧ U.accounts[idxOf instr ic]? = some { z with data := b }) fun U e => set_data hi hz e) fun _ U ⟨g1, g2⟩ => ?_
      exact own U _ false (B.trans g1) g2 hl hb ho hf
    · refine .ite (fun _ => .fail_bind _ _) fun e => ?_
      have e := Decidable.not_not.1 e
      exact own V z false B hz hl (by rw [hd, e]; exact hb) ho hf
  refine .bind (.looks (r := fun v => Has s.vm.mem (h + 72) (Bytes.le 8 v) ∧ v < 2 ^ 64) ?_) fun v W ⟨hv, hW⟩ => ?_
  · refine (Gives.loadU64 ca.lamports).mono fun v e => ?_
    have e : v = (s.vm.mem.load ca.lamports 8).toNat := e
    rw [e]
    exact ⟨has_load o L (by omega) C.lam, UInt64.toNat_lt _⟩
  rw [hW]
  refine .ite (fun _ => .bind (.lift (r := fun U => But (· = idxOf instr ic) T U ∧ U.accounts[idxOf instr ic]? = some { x with lamports := v }) fun U e => set_lamports hi hx e) fun _ U ⟨g1, g2⟩ => ?_) fun e => ?_
  · exact rest U _ g1 g2 hv rfl rfl rfl
  · have e := Decidable.not_not.1 e
    exact rest T x (.refl _ _) hx (by rw [e]; exact hv) rfl rfl rfl

/-- The length that the caller says of an account. -/
def claimed (m : Memory) (ca : CallerAccount) : Nat := (m.load ca.len 8).toNat

/-- **All of them**, one after another; no two are of one account. -/
theorem given_list {instr : InstrInfo} {s : SysState} (ix : s.ctx.instr = instr) (older : s.ctx.features.active .virtual_address_space_adjustments = false) (o : One s.vm.mem) (L : Lower s.memCfg) {infos : Nat} (H : Nat → Nat) :
    ∀ (cas : List CallerAccount) (V : TxnCtx) (r : Array Bool), (cas.map fun ca => idxOf instr ca.indexInCaller).Nodup →
      (∀ ca ∈ cas, ca.indexInCaller < instr.accounts.size ∧ (∃ j orig w, Copy_ s.vm.mem s.memCfg infos (H ca.indexInCaller) orig ca.indexInCaller j w (claimed s.vm.mem ca) ca) ∧ ∃ x, V.accounts[idxOf instr ca.indexInCaller]? = some x) →
      Goes s V (forIn cas r fun ca r => do let b ← Sys.updateCalleeAccount ca; pure (.yield (r.push (ca.writable || b)))) fun _ U => But (fun k => ∃ ca ∈ cas, k = idxOf instr ca.indexInCaller) V U ∧
        ∀ ca ∈ cas, ∀ x, V.accounts[idxOf instr ca.indexInCaller]? = some x → ∃ y, U.accounts[idxOf instr ca.indexInCaller]? = some y ∧ Agrees s.vm.mem (H ca.indexInCaller) (claimed s.vm.mem ca) y ∧ y.executable = x.executable
  | [], V, r, _, _ => .pure ⟨.refl _ _, fun _ h => by cases h⟩
  | ca :: cas, V, r, nd, each => by
    rw [List.map_cons, List.nodup_cons] at nd
    obtain ⟨hi, ⟨j, orig, w, C⟩, x, hx⟩ := each ca (List.mem_cons_self ..)
    have ne : ∀ c ∈ cas, idxOf instr c.indexInCaller ≠ idxOf instr ca.indexInCaller := fun c m e => nd.1 (List.mem_map.2 ⟨c, m, e⟩)
    rw [List.forIn_cons]
    refine .bind (R := fun q U => ∃ r', q = .yield r' ∧ But (· = idxOf instr ca.indexInCaller) V U ∧ ∃ y, U.accounts[idxOf instr ca.indexInCaller]? = some y ∧ Agrees s.vm.mem (H ca.indexInCaller) (claimed s.vm.mem ca) y ∧ y.executable = x.executable)
      (.bind (given_one ix older o L C hi hx) fun b U h => .pure ⟨_, rfl, h⟩) fun q U h => ?_
    obtain ⟨r', rfl, B, y, hy, ag, ex⟩ := h
    refine (given_list ix older o L (infos := infos) H cas U r' nd.2 fun c m => ?_).mono fun _ W ⟨B', k⟩ => ⟨?_, fun c m z hz => ?_⟩
    · obtain ⟨h1, h2, z, hz⟩ := each c (List.mem_cons_of_mem _ m)
      exact ⟨h1, h2, z, by rw [B.rest _ (ne c m)]; exact hz⟩
    · exact (B.mono fun k e => ⟨ca, List.mem_cons_self .., e⟩).trans (B'.mono fun k ⟨c, m, e⟩ => ⟨c, List.mem_cons_of_mem _ m, e⟩)
    · rcases List.mem_cons.1 m with rfl | m
      · rw [hx] at hz; cases hz
        exact ⟨y, by rw [B'.rest _ fun ⟨c, m, e⟩ => ne c m e.symm]; exact hy, ag, ex⟩
      · exact k c m z (by rw [B.rest _ (ne c m)]; exact hz)

theorem given_goes {instr : InstrInfo} {s : SysState} (ix : s.ctx.instr = instr) (older : s.ctx.features.active .virtual_address_space_adjustments = false) (o : One s.vm.mem) (L : Lower s.memCfg) {infos : Nat} (H : Nat → Nat) {cas : Array CallerAccount} {V : TxnCtx}
    (nd : (cas.toList.map fun ca => idxOf instr ca.indexInCaller).Nodup) (each : ∀ ca ∈ cas, ca.indexInCaller < instr.accounts.size ∧ (∃ j orig w, Copy_ s.vm.mem s.memCfg infos (H ca.indexInCaller) orig ca.indexInCaller j w (claimed s.vm.mem ca) ca) ∧ ∃ x, V.accounts[idxOf instr ca.indexInCaller]? = some x) :
    Goes s V (given cas) fun _ U => But (fun k => ∃ ca ∈ cas, k = idxOf instr ca.indexInCaller) V U ∧
      ∀ ca ∈ cas, ∀ x, V.accounts[idxOf instr ca.indexInCaller]? = some x → ∃ y, U.accounts[idxOf instr ca.indexInCaller]? = some y ∧ Agrees s.vm.mem (H ca.indexInCaller) (claimed s.vm.mem ca) y ∧ y.executable = x.executable := by
  unfold given
  rw [← Array.forIn_toList]
  have := given_list ix older o L (infos := infos) H cas.toList V #[] nd fun ca m => each ca (by simpa using m)
  simpa using this

#assert_std_axioms given_goes
end SolanaLift.Ran
