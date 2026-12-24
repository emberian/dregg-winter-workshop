-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Asked

/-!
# The callee is given what the caller made of its copies

Before the callee runs, each account that is passed on gets the lamports, the length, the data and the owner that the caller's copy has. Over the one buffer the data is copied out of it. Over regions the account has its data already, and gets the length.
`synced`: afterwards the two runs have the same accounts there (`Pair`, without these in its list).
-/

namespace SolanaLift.Layout
open Svm Svm.Sys SolanaLift.Refine SolanaLift.Path
open Cpi (exec)

set_option autoImplicit false
attribute [local irreducible] near

/-- From the accounts `T` and `T'`, with the memories `a` and `b` and any units: when `y` goes through over regions, `x` does over the one buffer; the memories stay, and the results and the accounts afterwards are related by `R`. -/
def Moves {α β : Type} (s t : SysState) (a b : Memory) (T T' : TxnCtx) (x : SysM α) (y : SysM β) (R : α → β → TxnCtx → TxnCtx → Prop) : Prop :=
  ∀ c r' t', exec y (at_ t c T' b) = (.ok r', t') → ∃ c' U' U r, t' = at_ t c' U' b ∧ exec x (at_ s c T a) = (.ok r, at_ s c' U a) ∧ R r r' U U'

namespace Moves
variable {α β γ δ : Type} {s t : SysState} {a b : Memory} {T T' : TxnCtx} {P : Plan}

theorem pure {x : α} {y : β} {R : α → β → TxnCtx → TxnCtx → Prop} (h : R x y T T') : Moves s t a b T T' (Pure.pure x) (Pure.pure y) R := fun c r' t' e => by
  cases e; exact ⟨c, T', T, x, rfl, rfl, h⟩

theorem bind {x : SysM α} {y : SysM β} {f : α → SysM γ} {g : β → SysM δ} {R : α → β → TxnCtx → TxnCtx → Prop} {R' : γ → δ → TxnCtx → TxnCtx → Prop} (h : Moves s t a b T T' x y R)
    (hf : ∀ u v U U', R u v U U' → Moves s t a b U U' (f u) (g v) R') : Moves s t a b T T' (x >>= f) (y >>= g) R' := fun c d t' e => by
  obtain ⟨v, t1, e1, e2⟩ := Cpi.Kept.ok_bind e
  obtain ⟨c1, U', U, u, rfl, h1, q⟩ := h c v t1 e1
  obtain ⟨c2, V', V, r, h2, h3, q'⟩ := hf u v U U' q c1 d t' e2
  exact ⟨c2, V', V, r, h2, by rw [Cpi.Sim.run_bind, h1]; exact h3, q'⟩

/-- What only looks moves nothing. -/
theorem of_looks {x : SysM α} {y : SysM β} {R : α → β → Prop} (h : Looks (at_ s 0 T a) (at_ t 0 T' b) x y R) : Moves s t a b T T' x y fun u v U U' => R u v ∧ T = U ∧ T' = U' := fun c r' t' e => by
  obtain ⟨c', u, h1, h2, q⟩ := h c r' t' e
  exact ⟨c', T', T, u, h1, h2, q, rfl, rfl⟩

/-- What a change of the accounts does. -/
theorem run_lift (s : SysState) (c : Nat) (F : TxnCtx → Except InstrError TxnCtx) (T : TxnCtx) (a : Memory) :
    exec (Sys.liftTxn F) (at_ s c T a) = match F T with | .ok U => (.ok (), at_ s c U a) | .error e => (.error (.failed (.instr e)), at_ s c T a) := by
  unfold Sys.liftTxn
  rw [Cpi.Sim.run_bind]
  show exec (match F T with | .ok t => _ | .error e => _) (at_ s c T a) = _
  cases F T <;> rfl

/-- A change of the accounts. -/
theorem lift {F G : TxnCtx → Except InstrError TxnCtx} {R : TxnCtx → TxnCtx → Prop} (h : ∀ U', G T' = .ok U' → ∃ U, F T = .ok U ∧ R U U') : Moves s t a b T T' (Sys.liftTxn F) (Sys.liftTxn G) fun _ _ => R := fun c r' t' e => by
  rw [run_lift] at e
  cases hg : G T' with
  | error x => rw [hg] at e; cases e
  | ok U' =>
    rw [hg] at e
    obtain ⟨U, h1, h2⟩ := h U' hg
    cases e
    exact ⟨c, U', U, (), rfl, by rw [run_lift, h1], h2⟩

theorem when {c c' : Prop} [Decidable c] [Decidable c'] {x y : SysM Unit} {k : SysM α} {k' : SysM β} {R : α → β → TxnCtx → TxnCtx → Prop} (Q : TxnCtx → TxnCtx → Prop) (hc : c ↔ c') (h : c' → Moves s t a b T T' x y fun _ _ => Q) (h' : ¬ c' → Q T T')
    (hk : ∀ U U', Q U U' → Moves s t a b U U' k k' R) : Moves s t a b T T' (if c then x >>= fun _ => k else k) (if c' then y >>= fun _ => k' else k') R := by
  by_cases e : c'
  · rw [ite_eq_left (hc.2 e), ite_eq_left e]; exact (h e).bind fun _ _ U U' q => hk U U' q
  · rw [ite_eq_right (fun n => e (hc.1 n)), ite_eq_right e]; exact hk T T' (h' e)

theorem fail (e : SyscallErr) (x : SysM α) {R : α → β → TxnCtx → TxnCtx → Prop} : Moves s t a b T T' x (Sys.fail e : SysM β) R := fun _ _ _ h => by cases h
theorem fail_bind (e : SyscallErr) (g : γ → SysM β) (x : SysM α) {R : α → β → TxnCtx → TxnCtx → Prop} : Moves s t a b T T' x ((Sys.fail e : SysM γ) >>= g) R := fun _ _ _ h => by cases h

theorem getCtx {f : InvokeCtx → SysM α} {g : InvokeCtx → SysM β} {R : α → β → TxnCtx → TxnCtx → Prop} (h : Moves s t a b T T' (f { s.ctx with txn := T }) (g { t.ctx with txn := T' }) R) : Moves s t a b T T' (Sys.getCtx >>= f) (Sys.getCtx >>= g) R := h

/-- What the older runtime alone looks at. -/
theorem left {x : SysM γ} {v : γ} {f : γ → SysM α} {y : SysM β} {R : α → β → TxnCtx → TxnCtx → Prop} (hx : ∀ c, exec x (at_ s c T a) = (.ok v, at_ s c T a)) (h : Moves s t a b T T' (f v) y R) : Moves s t a b T T' (x >>= f) y R := fun c r' t' e => by
  obtain ⟨c', U', U, r, h1, h2, q⟩ := h c r' t' e
  exact ⟨c', U', U, r, h1, by rw [Cpi.Sim.run_bind, hx]; exact h2, q⟩

theorem right {y : SysM γ} {v : γ} {g : γ → SysM β} {x : SysM α} {R : α → β → TxnCtx → TxnCtx → Prop} (hy : ∀ c, exec y (at_ t c T' b) = (.ok v, at_ t c T' b)) (h : Moves s t a b T T' x (g v) R) : Moves s t a b T T' x (y >>= g) R := fun c r' t' e => by
  rw [Cpi.Sim.run_bind, hy] at e; exact h c r' t' e

end Moves

theorem lamports_get {instr : InstrInfo} {T U : TxnCtx} {j n : Nat} {x : Account} (hj : j < instr.accounts.size) (e : T.accounts[idxOf instr j]? = some x) (h : T.setLamports instr j n = .ok U) : U.accounts[idxOf instr j]? = some { x with lamports := n } := by
  simp only [TxnCtx.setLamports, instrAcct_eq hj, e, Option.map_some] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i c; cases h; rw [e, ← c]
      · cases h; rw [set_get e, ite_eq_left rfl]

section
variable {T₀ : TxnCtx} {instr : InstrInfo} {regions : Array RegionDesc} {metas : Array AccMeta} {f f' : FeatureSet} {ch : Chained regions} {ne : 0 < regions.size} {s t : SysState}

/-- The two states with other accounts are related, if the tables are. -/
theorem Rel.with_txn {P : Plan} (r : Rel P s t) {L : Nat → Prop} {T T' : TxnCtx} (h : Tables L T T') : Rel P (at_ s 0 T s.vm.mem) (at_ t 0 T' t.vm.mem) :=
  { r with cu := rfl, ctx := { r.ctx with keys := h.keys, returnData := h.returnData, stack := h.stack, trace := h.trace } }

/-! ### What becomes of today's accounts -/

/-- The same transaction, but for what its accounts have. -/
structure Kin (T U : TxnCtx) : Prop where
  keys : U.keys = T.keys
  current : U.currentIdx = T.currentIdx
  size : U.accounts.size = T.accounts.size

theorem Kin.refl (T : TxnCtx) : Kin T T := ⟨rfl, rfl, rfl⟩
theorem Kin.trans {T U V : TxnCtx} (h : Kin T U) (g : Kin U V) : Kin T V := ⟨g.keys.trans h.keys, g.current.trans h.current, g.size.trans h.size⟩
theorem Kin.program {T U : TxnCtx} (h : Kin T U) (instr : InstrInfo) : U.programKey? instr = T.programKey? instr := by simp only [TxnCtx.programKey?, h.keys]

/-- **What the program `prog` may make of an account** `x`: only its owner changes its data or its owner, and nobody makes it longer than an account may be. -/
structure Tame (prog : Option Pubkey) (x y : Account) : Prop where
  flag : y.executable = x.executable
  size : y.data.size = x.data.size ∨ y.data.size ≤ maxPermittedDataLength
  owned : (y.data = x.data ∧ y.owner = x.owner) ∨ prog = some x.owner

theorem Tame.refl (prog : Option Pubkey) (x : Account) : Tame prog x x := ⟨rfl, .inl rfl, .inl ⟨rfl, rfl⟩⟩
theorem Tame.trans {prog : Option Pubkey} {x y z : Account} (h : Tame prog x y) (g : Tame prog y z) : Tame prog x z :=
  ⟨g.flag.trans h.flag, by rcases g.size with a | a; rcases h.size with b | b; exact .inl (a.trans b); exact .inr (by omega); exact .inr a, by
    rcases h.owned with ⟨a, b⟩ | a
    · rcases g.owned with ⟨c, d⟩ | c
      · exact .inl ⟨c.trans a, d.trans b⟩
      · exact .inr (by rw [c, b])
    · exact .inr a⟩

theorem owned_key {instr : InstrInfo} {T : TxnCtx} {j : Nat} {x : Account} (hj : j < instr.accounts.size) (e : T.accounts[idxOf instr j]? = some x) (h : T.isOwnedByCurrentProgram instr j = true) : T.programKey? instr = some x.owner := by
  rw [owned_eq hj e] at h
  cases hk : T.programKey? instr with
  | none => rw [hk] at h; cases h
  | some k => rw [hk] at h; simp only [decide_eq_true_eq] at h; rw [h]

theorem kin_set (T : TxnCtx) (k : Nat) (x : Account) : Kin T (T.setAccount k x) := ⟨rfl, rfl, by simp [TxnCtx.setAccount]⟩

theorem lamports_kin {instr : InstrInfo} {T U : TxnCtx} {j n : Nat} {x : Account} (hj : j < instr.accounts.size) (e : T.accounts[idxOf instr j]? = some x) (h : T.setLamports instr j n = .ok U) : Kin T U := by
  rw [(TxnCtx.setLamports_ok (idx := idxOf instr j) (a := x) (by rw [instrAcct_eq hj, e]; rfl) h).2.2]
  split
  · exact .refl T
  · exact kin_set _ _ _

theorem length_kin {instr : InstrInfo} {T U : TxnCtx} {j n : Nat} {x : Account} (hj : j < instr.accounts.size) (e : T.accounts[idxOf instr j]? = some x) (h : T.setDataLength instr j n = .ok U) : Kin T U ∧ T.programKey? instr = some x.owner := by
  refine ⟨?_, owned_key hj e (TxnCtx.setDataLength_ok h).2.2⟩
  unfold TxnCtx.setDataLength at h
  cases hr : T.canDataBeResized instr j n with
  | error e => simp [hr, bind, Except.bind] at h
  | ok u =>
    simp only [hr, instrAcct_eq hj, e, Option.map_some, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h; exact .refl T
    · cases h; exact ⟨rfl, rfl, by simp [TxnCtx.setAccount]⟩

theorem owner_kin {instr : InstrInfo} {T U : TxnCtx} {j : Nat} {o : Pubkey} {x : Account} (hj : j < instr.accounts.size) (e : T.accounts[idxOf instr j]? = some x) (h : T.setOwner instr j o = .ok U) : Kin T U ∧ T.programKey? instr = some x.owner := by
  have ia : T.instrAcct? instr j = some (idxOf instr j, x) := by rw [instrAcct_eq hj, e]; rfl
  refine ⟨?_, owned_key hj e (TxnCtx.setOwner_ok ia h).1⟩
  unfold TxnCtx.setOwner at h
  simp only [ia, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
    | (simp only [Except.ok.injEq] at h; subst h; first | exact .refl T | exact kin_set _ _ _)

/-- What the older runtime reads of an account's data in its buffer. -/
theorem serialized_read {P : Plan} {a : Memory} {l : Option Loc} {n c : Nat} {T : TxnCtx} : exec (Sys.readSerialized l n) (at_ s c T a) = (.ok (match l with | none => Bytes.zeros n | some l => (a.bytes l.region).extract l.off (l.off + n) ++ Bytes.zeros (n - ((a.bytes l.region).extract l.off (l.off + n)).size)), at_ s c T a) := by
  cases l <;> rfl

/-- The older buffer has the region's bytes at the account's place, and zeros. -/
theorem bytes_sized {P : Plan} {a b : Memory} (C : Cut P a b) {k : Nat} {r : InputRegion} (hr : b.input[k]? = some r) {n : Nat} (hn : n ≤ P.room k) : (a.bytes (.input 0)).extract (P.at_ k) (P.at_ k + n) = sized r.data n := by
  have hk : k < P.n := by rw [← C.count]; exact (Array.getElem?_eq_some_iff.1 hr).1
  have le := P.le_end hk
  have p := C.parts _ _ hr
  have lg := C.long
  apply Cpi.ba_ext
  · rw [sized_size, ByteArray.size_extract]; omega
  · intro i hi
    rw [ByteArray.size_extract] at hi
    rw [Cpi.get_extract _ _ _ _ (by omega)]
    unfold sized
    by_cases c : i < r.data.size
    · rw [Cpi.get_append _ _ _ (by simp only [ByteArray.size_extract, Path.zeros_size]; omega), ite_eq_left (by simp only [ByteArray.size_extract]; omega), Cpi.get_extract _ _ _ _ (by omega), Nat.zero_add]
      exact p.same i c
    · rw [Cpi.get_append _ _ _ (by simp only [ByteArray.size_extract, Path.zeros_size]; omega), ite_eq_right (by simp only [ByteArray.size_extract]; omega), Cpi.get_zeros]
      exact p.zero i (by omega) (by omega)

/-- The data, as each runtime takes it from the caller. -/
theorem take_same {α β : Type} (K : Known T₀ instr regions metas) {a b : Memory} {L : Nat → Prop} {T T' : TxnCtx} (P : Pair instr regions L T T') {j n : Nat} (hj : j < instr.accounts.size) (fj : Fresh instr j) {x x' : Account} (e : T.accounts[idxOf instr j]? = some x)
    (e' : T'.accounts[idxOf instr j]? = some x') (small : x'.data.size ≤ maxPermittedDataLength) {k : SysM α} {k1 k2 : SysM β} {R : α → β → TxnCtx → TxnCtx → Prop}
    (hk : ∀ U U', Pair instr regions (fun k => L k ∧ k ≠ idxOf instr j) U U' → (∀ k, k ≠ idxOf instr j → U'.accounts[k]? = T'.accounts[k]?) → U'.accounts[idxOf instr j]? = some { x' with data := sized x'.data n } → Kin T' U' →
      (T'.programKey? instr = some x'.owner → n ≤ maxPermittedDataLength → Moves s t a b U U' k k1 R) ∧ (x'.data.size = n → Moves s t a b U U' k k2 R)) :
    (T.canDataBeResized instr j n = .ok () → Moves s t a b T T' (Sys.liftTxn (fun t => t.setDataFromSlice instr j (sized x'.data n)) >>= fun _ => k) (if x'.data.size ≠ n then Sys.liftTxn (fun t => t.setDataLength instr j n) >>= fun _ => k1 else k2) R) ∧
    ∀ err, T.canDataBeResized instr j n = .error err → Moves s t a b T T' (if x.data ≠ sized x'.data n then (Sys.fail (.instr err) : SysM Unit) >>= fun _ => k else k)
      (if x'.data.size ≠ n then Sys.liftTxn (fun t => t.setDataLength instr j n) >>= fun _ => k1 else k2) R := by
  have ia : T.instrAcct? instr j = some (idxOf instr j, x) := by rw [instrAcct_eq hj, e]; rfl
  have ia' : T'.instrAcct? instr j = some (idxOf instr j, x') := by rw [instrAcct_eq hj, e']; rfl
  have sm := sized_size x'.data n
  -- What today's runtime does is `measure_`; it goes on with the first rest or the second.
  have main : ∀ {z : SysM α}, (∀ U, takeOver T instr j (sized x'.data n) = .ok U → ∀ c, exec z (at_ s c T a) = exec k (at_ s c U a)) →
      Moves s t a b T T' z (if x'.data.size ≠ n then Sys.liftTxn (fun t => t.setDataLength instr j n) >>= fun _ => k1 else k2) R := fun {z} hz c r' t' h => by
    by_cases sz : x'.data.size = n
    · rw [ite_eq_right (by simpa using sz)] at h
      obtain ⟨-, d2⟩ := P.data K hj fj e' (n := n) (by omega)
      obtain ⟨U, h1, h2, h3, h4⟩ := d2 T' (by unfold measure_; rw [ia']; simp [sz])
      obtain ⟨c', V', V, r, q1, q2, q3⟩ := (hk U T' h2 h3 h4 (.refl T')).2 sz c r' t' h
      exact ⟨c', V', V, r, q1, by rw [hz U h1]; exact q2, q3⟩
    · rw [ite_eq_left sz] at h
      obtain ⟨_, t1, e1, e2⟩ := Cpi.Kept.ok_bind h
      rw [Moves.run_lift] at e1
      cases hm : T'.setDataLength instr j n with
      | error err => rw [hm] at e1; cases e1
      | ok U' =>
        rw [hm] at e1
        cases e1
        have big : n ≤ maxPermittedDataLength := by
          by_cases big : n > maxPermittedDataLength
          · exfalso
            have : T'.setDataLength instr j n = .error .invalidRealloc := by simp only [TxnCtx.setDataLength, TxnCtx.canDataBeResized, ia', big, ite_true]; rfl
            rw [this] at hm; cases hm
          · omega
        obtain ⟨-, d2⟩ := P.data K hj fj e' big
        obtain ⟨U, h1, h2, h3, h4⟩ := d2 U' (by unfold measure_; rw [ia']; simp only [ne_eq, sz, not_false_eq_true, ite_true]; exact hm)
        obtain ⟨kn, ow⟩ := length_kin hj e' hm
        obtain ⟨c', V', V, r, q1, q2, q3⟩ := (hk U U' h2 h3 h4 kn).1 ow big c r' t' e2
        exact ⟨c', V', V, r, q1, by rw [hz U h1]; exact q2, q3⟩
  refine ⟨fun h => main fun U h1 c => ?_, fun err h => main fun U h1 c => ?_⟩
  · unfold takeOver at h1
    rw [sm, h] at h1
    have h1 : T.setDataFromSlice instr j (sized x'.data n) = .ok U := h1
    rw [Cpi.Sim.run_bind, Moves.run_lift, h1]
  · unfold takeOver at h1
    rw [sm, h, ia] at h1
    dsimp only at h1
    split at h1
    · cases h1
    · rename_i d
      rw [ite_eq_right d]; cases h1; rfl

/-- **One account is given what the caller made of its copy.** -/
theorem sync_one (S : Seen T₀ instr regions metas ch ne f f' s t) {L : Nat → Prop} {T T' : TxnCtx} (P : Pair instr regions L T T') {lenAt j n : Nat} {w : Bool} {ca ca' : CallerAccount} (hj : j < instr.accounts.size) (fj : Fresh instr j)
    (C : Copy (planOf regions ch ne) T₀ instr regions lenAt j n w ca ca' t) {x' : Account} (e' : T'.accounts[idxOf instr j]? = some x') (live : ∀ m h d r, Placed T₀ instr regions j m h d → t.vm.mem.input[m + 1]? = some r → r.data = x'.data)
    (small : x'.data.size ≤ maxPermittedDataLength) :
    Moves s t s.vm.mem t.vm.mem T T' (Sys.updateCalleeAccount ca) (Sys.updateCalleeAccount ca') fun _ r' U U' => Pair instr regions (fun k => L k ∧ k ≠ idxOf instr j) U U' ∧ (∀ k, k ≠ idxOf instr j → U'.accounts[k]? = T'.accounts[k]?) ∧ Kin T' U' ∧
      ∃ y, U'.accounts[idxOf instr j]? = some y ∧ y.data = sized x'.data n ∧ (r' = false → n = x'.data.size ∧ y.owner = x'.owner) ∧ Tame (T'.programKey? instr) x' y := by
  have K := S.caller.known
  obtain ⟨x, e⟩ := P.same.get e'
  obtain ⟨g1, g2, -, -⟩ := P.same.acct _ _ _ e e'
  have v1 : s.ctx.features.active .virtual_address_space_adjustments = false := by rw [S.caller.feats.1]; exact S.caller.layouts.older
  have v2 : t.ctx.features.active .virtual_address_space_adjustments = true := by rw [S.caller.feats.2]; exact S.caller.layouts.regions
  have v3 : t.ctx.features.active .account_data_direct_mapping = true := by rw [S.caller.feats.2]; exact S.caller.layouts.direct
  have ix : s.ctx.instr = instr := S.rel.ctx.instr.trans S.caller.ix
  have R0 := S.rel.with_txn P.same
  unfold Sys.updateCalleeAccount
  refine Moves.getCtx ?_
  dsimp only
  simp only [ix, S.caller.ix, C.index.1, C.index.2, instrAcct_eq hj, e, e', Option.map_some, v1, v2, v3, ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.false_and]
  rw [C.lamports'.1]
  refine Moves.bind (Moves.of_looks (Looks.load R0 C.lamports'.2)) fun lam lam' U U' q => ?_
  obtain ⟨⟨rfl, -⟩, rfl, rfl⟩ := q
  refine Moves.when (Q := fun U U' => Pair instr regions L U U' ∧ (∀ k, k ≠ idxOf instr j → U'.accounts[k]? = T'.accounts[k]?) ∧ U'.accounts[idxOf instr j]? = some { x' with lamports := lam } ∧ U.accounts[idxOf instr j]? = some { x with lamports := lam } ∧ Kin T' U') (by rw [g1])
    (fun _ => Moves.lift fun U' h => ?_) (fun n => ⟨P, fun _ _ => rfl, by rw [e']; have := Decidable.not_not.1 n; subst this; rfl, by rw [e]; have := Decidable.not_not.1 n; subst this; rw [← g1], .refl T'⟩) fun U U' q => ?_
  · obtain ⟨U, h1, h2, h3, h4⟩ := (P.lamports K hj e' lam).2 U' h
    exact ⟨U, h1, h2, h3, h4, lamports_get hj e h1, lamports_kin hj e' h⟩
  obtain ⟨P1, o1, e1', e1, k1⟩ := q
  -- The bytes that the older runtime copies.
  obtain ⟨m, h, d, pl, -⟩ := K.table.placed j hj fj
  have hm : m + 1 < t.vm.mem.input.size := by rw [S.rel.mem.count]; exact (Array.getElem?_eq_some_iff.1 pl.data).1
  have at1 := place_of (ch := ch) (ne := ne) pl.data
  have bs := bytes_sized S.rel.mem (Array.getElem?_eq_getElem hm) (n := n) (by rw [at1.2, pl.dataAt.2.2]; exact C.short)
  rw [at1.1, pl.dataAt.1, live m h d _ pl (Array.getElem?_eq_getElem hm)] at bs
  refine Moves.left (v := sized x'.data n) (fun c => ?_) (Moves.left (v := { s.ctx with txn := U }) (fun _ => rfl) (Moves.right (v := n) (fun c => ?_) ?_))
  · rw [serialized_read (P := planOf regions ch ne), C.bytes.1, C.bytes.2]
    by_cases n0 : n = 0
    · subst n0
      congr 2
      apply Cpi.ba_ext <;> simp [sized_size, Path.zeros_size]
    · rw [ite_eq_right n0]
      dsimp only
      rw [bs, sized_size, Nat.sub_self]
      congr 2
      exact ByteArray.append_empty
  · show (Except.ok (t.vm.mem.load ca'.len 8).toNat, _) = _
    rw [C.says]
  dsimp only
  rw [C.bytes.2]
  -- Its owner, after its data.
  have tail : ∀ (b' : Bool), (b' = false → n = x'.data.size) → (n = x'.data.size ∨ (T'.programKey? instr = some x'.owner ∧ n ≤ maxPermittedDataLength)) → ∀ V V', Pair instr regions (fun k => L k ∧ k ≠ idxOf instr j) V V' → (∀ k, k ≠ idxOf instr j → V'.accounts[k]? = U'.accounts[k]?) →
      V'.accounts[idxOf instr j]? = some { x' with lamports := lam, data := sized x'.data n } → Kin U' V' →
      Moves s t s.vm.mem t.vm.mem V V' (Sys.readPubkey ca.owner >>= fun o => if x.owner ≠ o then Sys.liftTxn (fun t => t.setOwner instr j o) >>= fun _ => pure true else pure false)
        (Sys.getCtx >>= fun _ => Sys.readPubkey ca'.owner >>= fun o => if x'.owner ≠ o then Sys.liftTxn (fun t => t.setOwner instr j o) >>= fun _ => pure true else pure b')
        fun _ r' U U' => Pair instr regions (fun k => L k ∧ k ≠ idxOf instr j) U U' ∧ (∀ k, k ≠ idxOf instr j → U'.accounts[k]? = T'.accounts[k]?) ∧ Kin T' U' ∧
          ∃ y, U'.accounts[idxOf instr j]? = some y ∧ y.data = sized x'.data n ∧ (r' = false → n = x'.data.size ∧ y.owner = x'.owner) ∧ Tame (T'.programKey? instr) x' y := fun b' hb hw V V' P2 o2 e2 k2 => by
    have sz : (sized x'.data n).size = x'.data.size ∨ (sized x'.data n).size ≤ maxPermittedDataLength := by rw [sized_size]; exact hw.imp_right And.right
    refine Moves.right (v := { t.ctx with txn := V' }) (fun _ => rfl) ?_
    rw [C.owner'.1]
    have R2 := S.rel.with_txn P2.same
    refine Moves.bind (Moves.of_looks (Looks.of_same R2 (fun c => Alike.readPubkey (t := with_ (at_ t 0 V' t.vm.mem) c) C.owner'.2) (Quiet.readPubkey _) (Quiet.readPubkey _))) fun o o' W W' q => ?_
    obtain ⟨rfl, rfl, rfl⟩ := q
    rw [g2]
    by_cases c : x'.owner = o
    · rw [ite_eq_right (by simpa using c), ite_eq_right (by simpa using c)]
      exact Moves.pure ⟨P2, fun k nk => (o2 k nk).trans (o1 k nk), k1.trans k2, _, e2, rfl, fun h => ⟨hb h, rfl⟩, rfl, sz, hw.imp (fun h => ⟨by rw [h]; exact sized_self _, rfl⟩) And.left⟩
    · rw [ite_eq_left c, ite_eq_left c]
      refine Moves.bind (Moves.lift (R := fun W W' => Pair instr regions (fun k => L k ∧ k ≠ idxOf instr j) W W' ∧ (∀ k, k ≠ idxOf instr j → W'.accounts[k]? = T'.accounts[k]?) ∧ Kin T' W' ∧ ∃ y, W'.accounts[idxOf instr j]? = some y ∧ y.data = sized x'.data n ∧ Tame (T'.programKey? instr) x' y) fun W' h => ?_)
        fun _ _ X X' q => Moves.pure ⟨q.1, q.2.1, q.2.2.1, by obtain ⟨y, h1, h2, h3⟩ := q.2.2.2; exact ⟨y, h1, h2, (fun h => by cases h), h3⟩⟩
      obtain ⟨W, h1, h2, h3, h4⟩ := (P2.owner hj e2 (fun h => h.2 rfl) o).2 W' h
      obtain ⟨k3, ow⟩ := owner_kin hj e2 h
      exact ⟨W, h1, h2, fun k nk => (h3 k nk).trans ((o2 k nk).trans (o1 k nk)), (k1.trans k2).trans k3, _, h4, rfl, rfl, sz, .inr (by rw [← (k1.trans k2).program instr]; exact ow)⟩
  have ways := take_same (s := s) (t := t) (a := s.vm.mem) (b := t.vm.mem) K P1 hj fj e1 e1' (n := n) small (fun V V' h1 h2 h3 h4 => ⟨fun ow big => tail true (fun h => by cases h) (.inr ⟨by rw [← k1.program instr]; exact ow, big⟩) V V' h1 h2 h3 h4, fun sz => tail false (fun _ => sz.symm) (.inl sz.symm) V V' h1 h2 h3 h4⟩)
  cases hr : U.canDataBeResized instr j n with
  | ok u => exact ways.1 hr
  | error err => exact ways.2 err hr

/-- A loop over the caller's copies. -/
theorem Moves.forIn_two {β γ ζ η : Type} {a b : Memory} {xs : Array ζ} {ys : Array η} (sz : xs.size = ys.size) (I : Nat → β → γ → TxnCtx → TxnCtx → Prop) {x : ζ → β → SysM (ForInStep β)} {y : η → γ → SysM (ForInStep γ)}
    (step : ∀ (q : Nat) c d u v U U', xs[q]? = some c → ys[q]? = some d → I q u v U U' → Moves s t a b U U' (x c u) (y d v) fun u v V V' => ∃ u' v', u = .yield u' ∧ v = .yield v' ∧ I (q + 1) u' v' V V') {u : β} {v : γ} {T T' : TxnCtx} (h : I 0 u v T T') :
    Moves s t a b T T' (forIn xs u x) (forIn ys v y) (I xs.size) := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  have go : ∀ (l : List ζ) (l' : List η) (q : Nat) (u : β) (v : γ) (U U' : TxnCtx), q + l.length = xs.size → l.length = l'.length → (∀ i c, l[i]? = some c → xs[q + i]? = some c) → (∀ i c, l'[i]? = some c → ys[q + i]? = some c) → I q u v U U' →
      Moves s t a b U U' (forIn l u x) (forIn l' v y) (I xs.size) := by
    intro l
    induction l with
    | nil =>
      intro l' q u v U U' e e' _ _ h
      obtain rfl : l' = [] := List.length_eq_zero_iff.1 e'.symm
      simp only [List.length_nil, Nat.add_zero] at e; subst e; exact Moves.pure h
    | cons c l ih =>
      intro l' q u v U U' e e' m m' h
      cases l' with
      | nil => cases e'
      | cons d l' =>
        rw [List.forIn_cons, List.forIn_cons]
        refine Moves.bind (step q c d u v U U' (m 0 c rfl) (m' 0 d rfl) h) fun u' v' V V' h => ?_
        obtain ⟨u1, v1, rfl, rfl, h⟩ := h
        exact ih l' (q + 1) u1 v1 V V' (by simp only [List.length_cons] at e; omega) (by simpa using e') (fun i c hc => by rw [show q + 1 + i = q + (i + 1) by omega]; exact m (i + 1) c hc)
          (fun i c hc => by rw [show q + 1 + i = q + (i + 1) by omega]; exact m' (i + 1) c hc) h
  exact go xs.toList ys.toList 0 u v T T' (by simp) (by simpa using sz) (fun i c hc => by simpa using hc) (fun i c hc => by simpa using hc) h

/-- What is so when the first `q` accounts were given what the caller made of its copies. `V'` is the table over regions before that, and `fl` says for which of them the region has to be looked at again. -/
structure Synced (instr : InstrInfo) (regions : Array RegionDesc) (L : Nat → Prop) (es : Array Entry) (V' : TxnCtx) (q : Nat) (fl : Array Bool) (U U' : TxnCtx) : Prop where
  pair : Pair instr regions (fun k => L k ∧ ∀ (p : Nat) (e : Entry), p < q → es[p]? = some e → k ≠ idxOf instr e.j) U U'
  rest : ∀ k, (∀ (p : Nat) (e : Entry), p < q → es[p]? = some e → k ≠ idxOf instr e.j) → U'.accounts[k]? = V'.accounts[k]?
  size : fl.size = q
  kin : Kin V' U'
  each : ∀ (p : Nat) (e : Entry), p < q → es[p]? = some e → ∃ x y v, V'.accounts[idxOf instr e.j]? = some x ∧ U'.accounts[idxOf instr e.j]? = some y ∧ y.data = sized x.data e.n ∧ fl[p]? = some v ∧
    (v = false → e.w = false ∧ e.n = x.data.size ∧ y.owner = x.owner) ∧ Tame (V'.programKey? instr) x y

/-- **The callee gets the same accounts** in both runs. -/
theorem synced (S : Seen T₀ instr regions metas ch ne f f' s t) {L : Nat → Prop} {T T' : TxnCtx} (P : Pair instr regions L T T') {infosVa cnt : Nat} {callee : InstrInfo} {i : Nat} {es : Array Entry} {cas cas' : Array CallerAccount}
    (C : Copies (planOf regions ch ne) T₀ instr regions infosVa cnt callee t i es cas cas')
    (live : ∀ j m h d (r : InputRegion) (x : Account), j < instr.accounts.size → Fresh instr j → Placed T₀ instr regions j m h d → t.vm.mem.input[m + 1]? = some r → T'.accounts[idxOf instr j]? = some x → r.data = x.data)
    (small : ∀ j x, j < instr.accounts.size → T'.accounts[idxOf instr j]? = some x → x.data.size ≤ maxPermittedDataLength) :
    Moves s t s.vm.mem t.vm.mem T T' (forIn cas (#[] : Array Bool) fun ca r => do let b ← Sys.updateCalleeAccount ca; pure (.yield (r.push (ca.writable || b))))
      (forIn cas' (#[] : Array Bool) fun ca r => do let b ← Sys.updateCalleeAccount ca; pure (.yield (r.push (ca.writable || b)))) fun _ fl U U' => Synced instr regions L es T' es.size fl U U' := by
  have sz : cas.size = cas'.size := C.size.1.trans C.size.2.symm
  rw [show es.size = cas.size from C.size.1.symm]
  refine Moves.forIn_two sz (fun q _ fl U U' => Synced instr regions L es T' q fl U U') (fun q ca ca' u fl U U' hc hc' h => ?_) ⟨?_, fun _ _ => rfl, rfl, .refl _, fun p _ h => absurd h (Nat.not_lt_zero p)⟩
  · have hq : q < es.size := by rw [← C.size.1]; exact (Array.getElem?_eq_some_iff.1 hc).1
    have he := Array.getElem?_eq_getElem hq
    generalize es[q] = e at he
    obtain ⟨hj, fj, -, c1, c2, z1, z2, cp⟩ := C.copy q e he
    rw [hc] at z1; rw [hc'] at z2; cases z1; cases z2
    have apart : ∀ (p : Nat) (e' : Entry), p < q → es[p]? = some e' → idxOf instr e.j ≠ idxOf instr e'.j := fun p e' lt h' c => by
      have := fresh_one S.caller.known.few hj (C.copy p e' h').1 fj (C.copy p e' h').2.1 c
      exact C.oneJ q p e e' he h' (by omega) this
    obtain ⟨x, hx⟩ := h.pair.there e.j hj fj
    have hx0 := hx
    rw [h.rest _ apart] at hx0
    refine Moves.bind (sync_one S h.pair hj fj cp hx (fun m h d r p hr => live _ m h d r x hj fj p hr hx0) (small _ x hj hx0)) fun _ b V V' r => Moves.pure ⟨_, _, rfl, rfl, ?_⟩
    obtain ⟨r1, r2, r3, y, hy, dy, fy, ty⟩ := r
    refine ⟨?_, fun k no => ?_, by simp [h.size], h.kin.trans r3, fun p e' hp he' => ?_⟩
    · have : (fun k => (L k ∧ ∀ (p : Nat) (e : Entry), p < q → es[p]? = some e → k ≠ idxOf instr e.j) ∧ k ≠ idxOf instr e.j) = fun k => L k ∧ ∀ (p : Nat) (e : Entry), p < q + 1 → es[p]? = some e → k ≠ idxOf instr e.j := by
        funext k
        simp only [eq_iff_iff]
        constructor
        · rintro ⟨⟨a, b⟩, c⟩
          refine ⟨a, fun p e' hp he' => ?_⟩
          by_cases c' : p = q
          · subst c'; rw [he] at he'; cases he'; exact c
          · exact b p e' (by omega) he'
        · rintro ⟨a, b⟩; exact ⟨⟨a, fun p e' hp he' => b p e' (by omega) he'⟩, b q e (by omega) he⟩
      rw [← this]; exact r1
    · rw [r2 k (no q e (by omega) he)]; exact h.rest k fun p e' hp he' => no p e' (by omega) he'
    · have szf := h.size
      by_cases c' : p = q
      · subst c'
        rw [he] at he'; cases he'
        refine ⟨x, y, _, hx0, hy, dy, by rw [← szf]; exact Array.getElem?_push_size .., fun h => ?_, by rw [← h.kin.program instr]; exact ty⟩
        rw [cp.writable.2, Bool.or_eq_false_iff] at h
        exact ⟨h.1, (fy h.2).1, (fy h.2).2⟩
      · obtain ⟨x1, y1, v1, g1, g2, g3, g4, g5⟩ := h.each p e' (by omega) he'
        have l := (Array.getElem?_eq_some_iff.1 g4).1
        exact ⟨x1, y1, v1, g1, by rw [r2 _ (apart p e' (by omega) he').symm]; exact g2, g3, by rw [Array.getElem?_push_lt l, ← Array.getElem?_eq_getElem l]; exact g4, g5⟩
  · have : (fun k => L k ∧ ∀ (p : Nat) (e : Entry), p < 0 → es[p]? = some e → k ≠ idxOf instr e.j) = L := by funext k; simp
    rw [this]; exact P

end
end SolanaLift.Layout
