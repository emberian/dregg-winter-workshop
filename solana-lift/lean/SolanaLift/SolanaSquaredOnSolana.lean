-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredTop
import PanZk.Zkvm.SolanaSquaredBook.OnSolana

/-!
# SolanaSquared, with what opens it on Solana

`solana_squared` says of a vault moved by checked batches that there is a ledger under its root, and that a frozen vault pays every account of it. Who has that ledger it does not say.

`KeptSettled` is such a vault that keeps a table (`Table`): a batch settles only when its records were shown (`Table.Shown`), as many as one settlement can copy, and they are written with the root. It opens by the same check: its first table is
shown record by record from an empty tree up to the root it opens with (`loaded_has`).

* `solana_has_the_settled_ledger`: **there is a ledger under the root, and the table has every one that is.**
* `everybody_leaves_by_what_solana_has`: every account's record is the last one in the table under its key, a page for it is made of the table, and in a frozen vault the holder is paid.

The hypotheses are those of `solana_squared`. None is about who kept anything.

**Who has the table.** `Table` is a list here. That a program's accounts on Solana are such a table, and that its `settle` does to them what `Table.wrote` does, is tested of the Rust vault and not proved. Nor
is a page computed here: `Table.Has.page` says that there is one with the table's record and blocks. The reader in Rust builds it from the table and compares its root with the vault's.
-/

namespace SolanaLift.SolanaSquared
open Svm SolanaLift.SbpfZkExec PanZk.Zkvm
open PanZk.Zkvm.SolanaSquared (Config L2State native net)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked Dg Word BookCfg Good StateIn RootIn NextDeposits Crossing rootOf Native Backed Vault Under Takes lam out slot enc amt Moves
  Table lastAt Page Puts mapRoot treeRoot chain ChainIn empty_whole loaded_has)

set_option autoImplicit false

variable {M : Type} {K : SbpfWordSem.Dig → SbpfWordSem.Dig → SbpfWordSem.Dig} {H : Comp} {Q : Asked} {N : Native M} {vault inst : Dg} {cfg : Config} {env : ExecEnv} {r : Reading}

/-- **A vault that keeps what opens it.** As `Settled`; it opens with the records `ws` that were put from the empty tree up to its root (`bare`: the 32 constants that an empty tree is of were hashed); and with each batch the records it wrote are shown, at most `most` of them, and kept. -/
inductive KeptSettled (K : SbpfWordSem.Dig → SbpfWordSem.Dig → SbpfWordSem.Dig) (env : ExecEnv) (r : Reading) (H : Comp) (Q : Asked) (N : Native M) (vault inst : Dg) (cfg : Config)
    (most : Nat) : Vault → Table → Prop where
  | opened {s : L2State} {ws : List (List Dg)} {a d rg c m : Dg} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (z : s.inbox = 0) (b : Backed s) (none_ : net s.vault native = 0) (now lease wind : Nat)
      (bare : ∀ i < 32, Q (treeRoot H i fun _ => Dg.zero) (treeRoot H i fun _ => Dg.zero)) (puts : Puts H Q (mapRoot H fun _ => Dg.zero) ws a)
      (low : ChainIn H Q Dg.zero [a, d, c]) (top : ChainIn H Q Dg.zero [chain H [a, d, c], rg, m]) (root : rootOf H s = chain H [chain H [a, d, c], rg, m]) :
      KeptSettled K env r H Q N vault inst cfg most ⟨[], 0, [], rootOf H s, now, lease, wind, false, [], [], [], [], 0, []⟩ ⟨ws, d, rg, c, m⟩
  | batch {v : Vault} {t : Table} {post : Dg} {ds es : List Crossing} {ws : List (List Dg)} {d rg c m : Dg} (now : Nat) (h : KeptSettled K env r H Q N vault inst cfg most v t)
      (live : v.frozen = false) (checks : Checks K env r H Q N inst v.root post ds es) (nd : NextDeposits H Q cfg v.inbox ds) (queue : Recorded cfg v)
      (recorded : v.inbox + ds.length ≤ v.deposits.length)
      (covered : amt (v.exits ++ es.map fun e => (e.to, e.lamports)) ≤ amt (v.deposits.take (v.inbox + ds.length)))
      (shown : Table.Shown H Q v.root post ws d rg c m) (fits : ws.length ≤ most) :
      KeptSettled K env r H Q N vault inst cfg most
        { v with inbox := v.inbox + ds.length, exits := v.exits ++ es.map fun e => (e.to, e.lamports), root := post, settledAt := now } (t.wrote ws d rg c m)
  | other {v v' : Vault} {t : Table} {ps : List (Dg × Nat)} (now : Nat) (h : KeptSettled K env r H Q N vault inst cfg most v t) (m : Moves H Q N vault now v ps v')
      (no_batch : v'.root = v.root ∧ v'.inbox = v.inbox ∧ v'.exits = v.exits) : KeptSettled K env r H Q N vault inst cfg most v' t

/-- It is a vault of `Settled`. -/
theorem KeptSettled.settled {most : Nat} {v : Vault} {t : Table} (h : KeptSettled K env r H Q N vault inst cfg most v t) : Settled K env r H Q N vault inst cfg v := by
  induction h with
  | opened g w ri z b none_ now lease wind _ _ _ _ _ => exact .opened g w ri z b none_ now lease wind
  | batch now _ live checks nd queue recorded covered _ _ ih => exact .batch now ih live checks nd queue recorded covered
  | other now _ m no_batch ih => exact .other now ih m no_batch

/-- **The table has every ledger that is under the root**, so it has the one that there is. -/
theorem KeptSettled.has (nb : ¬ PanZk.Zkvm.SolanaSquared.Book.Broken H Q) (bc : BookCfg H Q cfg) {most : Nat} {v : Vault} {t : Table} (h : KeptSettled K env r H Q N vault inst cfg most v t) :
    ∀ {s : L2State}, Under H Q v s → t.Has H Q s := by
  induction h with
  | opened _ _ _ _ _ _ _ _ _ bare puts low top root => intro s u; exact loaded_has nb bare puts low top u.within u.asked (u.root.symm.trans root)
  | batch _ h _ _ _ _ _ _ shown _ ih =>
    intro s u
    obtain ⟨s₀, u₀, _⟩ := settled_under nb bc h.settled
    exact shown.has nb u₀.within u₀.asked u₀.root.symm u.within u.asked u.root.symm (ih u₀)
  | other _ h _ no_batch ih =>
    intro s u
    obtain ⟨s₀, u₀, _⟩ := settled_under nb bc h.settled
    exact (ih u₀).same_root nb u₀.within u₀.asked u.within u.asked (by rw [← u.root, ← u₀.root, no_batch.1])

/-- **There is a ledger under the root, and the table has every one that is.** -/
theorem solana_has_the_settled_ledger (nb : ¬ PanZk.Zkvm.SolanaSquared.Book.Broken H Q) (bc : BookCfg H Q cfg) {most : Nat} {v : Vault} {t : Table}
    (h : KeptSettled K env r H Q N vault inst cfg most v t) : (∃ s, Under H Q v s ∧ s.inbox = v.inbox) ∧ ∀ s, Under H Q v s → t.Has H Q s :=
  ⟨settled_under nb bc h.settled, fun _ u => h.has nb bc u⟩

/-- **Everybody leaves by what Solana has.** There is a ledger under the root, and of every one that is, each account is in the table, and leaves. -/
theorem everybody_leaves_by_what_solana_has (nb : ¬ PanZk.Zkvm.SolanaSquared.Book.Broken H Q) (bc : BookCfg H Q cfg) {most : Nat} {v : Vault} {t : Table}
    (h : KeptSettled K env r H Q N vault inst cfg most v t) (now : Nat) :
    (∃ s, Under H Q v s) ∧ ∀ s, Under H Q v s → v.root = t.root H ∧
      (∀ i R, lastAt t.records i = some R → ∃ e ∈ s.accounts, slot e.1 = i ∧ enc e.1 e.2 = R) ∧
      (∀ e ∈ s.accounts, lastAt t.records (slot e.1) = some (enc e.1 e.2) ∧
        (∃ p : Page, p.record = enc e.1 e.2 ∧ p.done = t.done ∧ p.registry = t.registry ∧ p.counts = t.counts ∧ p.sums = t.sums ∧ p.Shows H Q v.root) ∧
        (v.frozen = true → ∀ p to n, Takes H Q N vault (enc e.1 e.2) (out v.escaped (slot e.1)) p to n → 0 < n → out v.escaped (slot e.1) + n ≤ lam e.2 →
          ∃ v', Moves H Q N vault now v [(to, n)] v')) ∧
      (v.frozen = false → v.settledAt + v.lease + v.wind < now → Moves H Q N vault now v [] { v with frozen := true }) := by
  obtain ⟨⟨s₀, u₀, _⟩, all⟩ := solana_has_the_settled_ledger nb bc h
  have locked := PanZk.Zkvm.SolanaSquared.Book.no_permanent_lock_under_dead_committee nb (settled_reached h.settled) now
  refine ⟨⟨s₀, u₀⟩, fun s u => ?_⟩
  have has := all s u
  refine ⟨u.root.trans has.root, fun i R l => has.only nb u.good u.within l, fun e m => ⟨has.record nb u.good u.within m, ?_, fun f => ?_⟩, locked.1⟩
  · obtain ⟨p, _, hr, hd, hg, hc, hs, sh⟩ := has.page nb u m
    exact ⟨p, hr, hd, hg, hc, hs, sh⟩
  · exact (locked.2 f u).2.2.1 e m

/-- **A vault opens over nothing with an empty table.** What was hashed for it is the 32 constants and the two chains up to its root. -/
theorem KeptSettled.opened_empty {s : L2State} (nothing : s = ⟨[], [], [(native, 0)], 0, 0, [], 0, 0⟩) (bare : ∀ i < 32, Q (treeRoot H i fun _ => Dg.zero) (treeRoot H i fun _ => Dg.zero))
    (ri : RootIn H Q s) (most now lease wind : Nat) :
    KeptSettled K env r H Q N vault inst cfg most ⟨[], 0, [], rootOf H s, now, lease, wind, false, [], [], [], [], 0, []⟩
      ⟨[], mapRoot H fun _ => Dg.zero, mapRoot H fun _ => Dg.zero, Dg.zero, Dg.zero⟩ := by
  subst nothing
  have e := empty_whole bare
  have top := ri.2
  simp only [PanZk.Zkvm.SolanaSquared.header, PanZk.Zkvm.SolanaSquared.Book.commit, PanZk.Zkvm.SolanaSquared.Book.nar_wide] at top
  have no {α : Type} {p : α → Prop} : ∀ x ∈ ([] : List α), p x := fun _ h => absurd h List.not_mem_nil
  have w : StateIn H Q ⟨[], [], [(native, 0)], 0, 0, [], 0, 0⟩ := ⟨⟨e, no⟩, ⟨e, no⟩, ⟨e, no⟩, fun _ h => absurd h List.not_mem_nil⟩
  refine .opened ⟨⟨no, no, .nil⟩, ⟨no, .nil⟩, ⟨no, .nil⟩, ⟨0, by decide, rfl⟩, by decide, by decide, by decide, by decide⟩ w ri rfl rfl rfl now lease wind
    bare (.nil _) ri.1 top ?_
  simp only [rootOf, PanZk.Zkvm.SolanaSquared.Book.headerRoot, PanZk.Zkvm.SolanaSquared.header, PanZk.Zkvm.SolanaSquared.Book.commit, PanZk.Zkvm.SolanaSquared.Book.nar_wide]
  rfl

end SolanaLift.SolanaSquared

#assert_std_axioms SolanaLift.SolanaSquared.KeptSettled.settled SolanaLift.SolanaSquared.KeptSettled.has SolanaLift.SolanaSquared.KeptSettled.opened_empty SolanaLift.SolanaSquared.solana_has_the_settled_ledger SolanaLift.SolanaSquared.everybody_leaves_by_what_solana_has
