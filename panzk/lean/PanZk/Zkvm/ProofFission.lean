-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredL2

/-!
# Many transactions on one account, which moves once

`K` transactions of the SolanaSquared kernel that contend on one account (`hot`) change it `K` times, and each change opens the
ledger at it. Here the changes are the rows of one table, each row's account before being the row above's after (`Linked`), and
the ledger is opened at the account once, for the first row's and the last's.

* `FissionedChainSpec`: what is asked of a path through a contract: on inputs its guard admits, the step's account has the
  balances the step says it moved, none below zero.
* `fissioned_subchain_telescopes`: the kernel, given the `K` transactions one after another, accepts them and ends in the ledger
  that has the last row's account at `hot`, put there once.
* `fissioned_exec_agrees`: one transaction with the net leg of `hot` and all the other accounts' legs, which is what the step
  book proves, leaves the same ledger, fees and vault. The two differ in the nonce of `hot`, which counts its legs, and in the
  list of transactions done.

**The pool.** `fill` is a constant-product pool's answer to an order: a fee in lamports, the token's transfer fee as Token-2022
takes it (parts of 10,000 rounded up, up to a cap), the quote rounded down, and the order left unfilled when it would be paid
less than its owner takes. `cpmmSpec` is its `FissionedChainSpec`. `ProofFission/Sound.lean` has what an accepted proof says.

* `cpmm_fission_lane_sound`: the divisions a lane checks (`Cert`) are the ones `fill` makes.
* `cpmm_fission_zero_inflation`: what the pool's account gains over a batch, the orders' owners lose, of every asset.
* `cpmm_fission_k_monotone`: the product of the reserves never falls.
-/

namespace PanZk.Zkvm.ProofFission

open PanZk.Bushel (DeltaVec AssetDelta)
open PanZk.Zkvm.SolanaSquared

set_option autoImplicit false

/-! ## Ledgers -/

theorem put_put (k : Key) (v w : Account) : ∀ l : Ledger, put k w (put k v l) = put k w l
  | [] => by simp [put]
  | (j, a) :: l => by
    by_cases h : j = k
    · subst h; simp [put]
    · simp [put, h, put_put k v w l]

theorem put_get {k : Key} {v : Account} : ∀ {l : Ledger}, get k l = some v → put k v l = l
  | [], h => by simp [SolanaSquared.get] at h
  | (j, a) :: l, h => by
    by_cases e : j = k
    · subst e; simp only [SolanaSquared.get, ite_true, Option.some.injEq] at h; simp [put, h]
    · simp only [SolanaSquared.get, e, ite_false] at h; simp [put, e, put_get h]

/-- Changes of two accounts that are there are in either order. -/
theorem put_comm {j k : Key} (ne : j ≠ k) (a b : Account) : ∀ {l : Ledger}, (get j l).isSome → (get k l).isSome →
    put j a (put k b l) = put k b (put j a l)
  | [], h, _ => by simp [SolanaSquared.get] at h
  | (i, c) :: l, hj, hk => by
    by_cases ej : i = j
    · subst ej; simp [put, ne]
    · by_cases ek : i = k
      · subst ek; simp [put, ej]
      · simp only [SolanaSquared.get, ej, ek, ite_false] at hj hk
        simp [put, ej, ek, put_comm ne a b hj hk]

variable {P : Type}

/-- Legs of other accounts do not see what is at `k`. -/
theorem legAll_put {be : Backend P} {tx : Digest} {slot : Nat} {k : Key} (v : Account) : ∀ (gs : List (Leg P)) {l l' : Ledger},
    (get k l).isSome → k ∉ gs.map (·.key) → legAll be tx slot l gs = some l' → legAll be tx slot (put k v l) gs = some (put k v l')
  | [], l, l', _, _, h => by simp only [legAll, Option.some.injEq] at h ⊢; rw [h]
  | g :: gs, l, l', hk, m, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at m
    simp only [legAll] at h
    split at h
    · cases h
    rename_i l₁ e
    obtain ⟨u, gu, ok, sol, l1⟩ := leg_some e
    have own := leg_inKey e gu
    subst l1
    have there : (get k (put g.key (.vk (u.after g)) l)).isSome := by rw [get_put, ite_eq_right (Ne.symm m.1)]; exact hk
    have e' : leg be tx slot (put k v l) g = some (put k v (put g.key (.vk (u.after g)) l)) := by
      unfold leg
      rw [get_put, ite_eq_right m.1, gu]
      simp only [ok, sol, own, Bool.and_self, ite_true]
      rw [put_comm (Ne.symm m.1) _ _ (by rw [gu]; rfl) hk]
    simp only [legAll, e']
    exact legAll_put v gs there m.2 h

theorem legAll_append {be : Backend P} {tx : Digest} {slot : Nat} : ∀ (gs hs : List (Leg P)) {l l' : Ledger},
    legAll be tx slot l gs = some l' → legAll be tx slot l (gs ++ hs) = legAll be tx slot l' hs
  | [], _, _, _, h => by simp only [legAll, Option.some.injEq] at h; rw [h]; rfl
  | g :: gs, hs, l, l', h => by
    simp only [legAll] at h
    split at h
    · cases h
    rename_i l₁ e
    simp only [List.cons_append, legAll, e]
    exact legAll_append gs hs h

/-- What a leg does, without what shows it. -/
def effect (g : Leg P) : Key × Digest × DeltaVec × Nat := (g.key, g.commitment, g.deltas, g.skip)

/-- An account's leg carried out. -/
def carry (l : Ledger) (e : Key × Digest × DeltaVec × Nat) : Ledger :=
  match get e.1 l with
  | some (.vk v) => put e.1 (.vk { v with commitment := e.2.1, port := adjust v.port (ofDeltas e.2.2.1), nonce := v.nonce + e.2.2.2 + 1 }) l
  | _ => l

theorem legAll_carry {be : Backend P} {tx : Digest} {slot : Nat} : ∀ (gs : List (Leg P)) {l l' : Ledger},
    legAll be tx slot l gs = some l' → l' = (gs.map effect).foldl carry l
  | [], l, l', h => by simp only [legAll, Option.some.injEq] at h; exact h.symm
  | g :: gs, l, l', h => by
    simp only [legAll] at h
    split at h
    · cases h
    rename_i l₁ e
    obtain ⟨u, gu, _, _, rfl⟩ := leg_some e
    rw [legAll_carry gs h]
    simp only [List.map_cons, List.foldl_cons]
    congr 1
    simp only [carry, effect, gu]
    rfl

theorem legAllCfg_carry {cfg : Config} {be : Backend P} {tx : Digest} {slot : Nat} : ∀ (gs : List (Leg P)) {l l' : Ledger},
    legAllCfg cfg be tx slot l gs = some l' → l' = (gs.map effect).foldl carry l
  | [], l, l', h => by simp only [legAllCfg, Option.some.injEq] at h; exact h.symm
  | g :: gs, l, l', h => by
    simp only [legAllCfg] at h
    split at h
    · cases h
    rename_i l₁ e
    obtain ⟨u, gu, _, _, rfl⟩ := legCfg_some e
    rw [legAllCfg_carry gs h]
    simp only [List.map_cons, List.foldl_cons]
    congr 1
    simp only [carry, effect, gu]
    rfl

/-! ## A path through a contract, as rows -/

variable {S I : Type}

/-- **A path summary of an account's contract.** On inputs `guard` admits, `step` is what the contract does to the account whose
state is `S`, and `moves` what it moves into it. -/
structure FissionedChainSpec (S I : Type) where
  guard : S → I → Prop
  step : S → I → S
  commitment : S → Digest
  port : S → Balances
  moves : S → I → DeltaVec
  port_step : ∀ s i, guard s i → adjust (port s) (ofDeltas (moves s i)) = port (step s i)
  solvent_step : ∀ s i, guard s i → solvent (port (step s i)) = true

/-- One lane. -/
structure Row (S I : Type) where
  pre : S
  input : I
  post : S

/-- What a lane's own constraints say. -/
def Row.Ok (F : FissionedChainSpec S I) (r : Row S I) : Prop := F.guard r.pre r.input ∧ r.post = F.step r.pre r.input

/-- The link of adjacent lanes. -/
def Linked : List (Row S I) → Prop
  | r :: r' :: rs => r.post = r'.pre ∧ Linked (r' :: rs)
  | _ => True

/-- Lanes from `s` to `t`. -/
def Chain (F : FissionedChainSpec S I) : S → List (Row S I) → S → Prop
  | s, [], t => s = t
  | s, r :: rs, t => r.pre = s ∧ r.Ok F ∧ Chain F r.post rs t

/-- Lanes good by themselves and linked are a run, from the first's state to the last's. -/
theorem chain_of_linked {F : FissionedChainSpec S I} : ∀ (r : Row S I) (rs : List (Row S I)), (∀ x ∈ r :: rs, x.Ok F) → Linked (r :: rs) →
    Chain F r.pre (r :: rs) ((r :: rs).getLast (List.cons_ne_nil _ _)).post
  | r, [], ok, _ => ⟨rfl, ok r List.mem_cons_self, rfl⟩
  | r, r' :: rs, ok, ⟨e, l⟩ => by
    refine ⟨rfl, ok r List.mem_cons_self, ?_⟩
    rw [List.getLast_cons (List.cons_ne_nil _ _), e]
    exact chain_of_linked r' rs (fun x m => ok x (List.mem_cons_of_mem _ m)) l

/-- Generate the linked rows obtained by stepping `F` from `s` over `is`. -/
def buildRows (F : FissionedChainSpec S I) : S → List I → List (Row S I)
  | _, [] => []
  | s, i :: is => ⟨s, i, F.step s i⟩ :: buildRows F (F.step s i) is

theorem buildRows_post (F : FissionedChainSpec S I) :
    ∀ (s : S) (is : List I) {r : Row S I}, r ∈ buildRows F s is → r.post = F.step r.pre r.input
  | _, [], _, h => absurd h List.not_mem_nil
  | s, i :: is, _, h => by
    rcases List.mem_cons.1 h with rfl | h'
    · rfl
    · exact buildRows_post F (F.step s i) is h'

/-- Rows generated by stepping `F` are adjacent-linked. -/
theorem buildRows_linked (F : FissionedChainSpec S I) : ∀ (s : S) (is : List I), Linked (buildRows F s is)
  | _, [] => trivial
  | _, [_] => trivial
  | s, i :: i' :: is => ⟨rfl, buildRows_linked F (F.step s i) (i' :: is)⟩

/-- Every valid `Chain` of lanes has adjacent post/pre states linked. -/
theorem Chain.linked {F : FissionedChainSpec S I} : ∀ {s t : S} {rs : List (Row S I)},
    Chain F s rs t → Linked rs
  | _, _, [], _ => trivial
  | _, _, [_], _ => trivial
  | _, _, _ :: _ :: _, ⟨_, _, hrest⟩ => ⟨hrest.1.symm, Chain.linked hrest⟩

/-- Guarded stepped rows form a `Chain` by `chain_of_linked`. -/
theorem buildRows_chain {F : FissionedChainSpec S I} (s : S) (i : I) (is : List I)
    (hg : ∀ r ∈ buildRows F s (i :: is), F.guard r.pre r.input) :
    Chain F s (buildRows F s (i :: is)) ((buildRows F s (i :: is)).getLast (by simp [buildRows])).post :=
  chain_of_linked ⟨s, i, F.step s i⟩ (buildRows F (F.step s i) is)
    (fun r hr => ⟨hg r hr, buildRows_post F s (i :: is) hr⟩)
    (buildRows_linked F s (i :: is))

/-- What a transaction does beside its leg of the hot account. -/
structure Side (P : Type) where
  tx : Digest
  /-- Legs of other accounts. -/
  cold : List (Leg P)
  fee : Nat
  /-- The proof of its leg of the hot account. -/
  proof : P

/-- The hot account in the state `σ`. -/
def hotAccount (F : FissionedChainSpec S I) (vk : Digest) (floor : Option Digest) (σ : S) (n : Nat) : Account :=
  .vk ⟨vk, floor, F.commitment σ, F.port σ, n⟩

/-- The transaction of one row. -/
def rowExec (F : FissionedChainSpec S I) (hot : Key) (x : Row S I × Side P) : Exec P :=
  ⟨x.2.tx, [], .builtin x.2.proof, x.2.cold ++ [⟨hot, F.commitment x.1.post, F.moves x.1.pre x.1.input, x.2.proof, 0⟩], [], x.2.fee⟩

/-- The other accounts' legs, transaction by transaction. -/
def coldAll (be : Backend P) (slot : Nat) : Ledger → List (Side P) → Option Ledger
  | l, [] => some l
  | l, x :: xs =>
    match legAll be x.tx slot l x.cold with
    | none => none
    | some l' => coldAll be slot l' xs

theorem coldAll_put {be : Backend P} {slot : Nat} {k : Key} (v : Account) : ∀ (xs : List (Side P)) {l l' : Ledger}, (get k l).isSome →
    (∀ x ∈ xs, k ∉ x.cold.map (·.key)) → coldAll be slot l xs = some l' → coldAll be slot (put k v l) xs = some (put k v l')
  | [], l, l', _, _, h => by simp only [coldAll, Option.some.injEq] at h ⊢; rw [h]
  | x :: xs, l, l', hk, m, h => by
    simp only [coldAll] at h
    split at h
    · cases h
    rename_i l₁ e
    have mx := m x List.mem_cons_self
    simp only [coldAll, legAll_put v x.cold hk mx e]
    exact coldAll_put v xs (by rw [legAll_other x.cold e mx]; exact hk) (fun y my => m y (List.mem_cons_of_mem _ my)) h

theorem coldAll_carry {be : Backend P} {slot : Nat} : ∀ (xs : List (Side P)) {l l' : Ledger},
    coldAll be slot l xs = some l' → l' = ((xs.flatMap (·.cold)).map effect).foldl carry l
  | [], l, l', h => by simp only [coldAll, Option.some.injEq] at h; exact h.symm
  | x :: xs, l, l', h => by
    simp only [coldAll] at h
    split at h
    · cases h
    rename_i l₁ e
    rw [coldAll_carry xs h, legAll_carry x.cold e]
    simp only [List.flatMap_cons, List.map_append, List.foldl_append]

/-- What is asked of `K` transactions that contend on `hot`, from the kernel state `s` with `hot` at nonce `n`: every condition the
kernel puts on each, but for what the rows say. -/
structure Contends (F : FissionedChainSpec S I) (cfg : Config) (be : Backend P) (hot : Key) (vk : Digest) (s : L2State) (n : Nat)
    (xs : List (Row S I × Side P)) : Prop where
  /-- None has another leg of the hot account. -/
  apart : ∀ x ∈ xs, hot ∉ x.2.cold.map (·.key)
  distinct : (xs.map (·.2.tx)).Nodup
  fresh : ∀ x ∈ xs, x.2.tx ∉ s.done
  does : ∀ x ∈ xs, (rowExec F hot x).does cfg = true
  even : ∀ x ∈ xs, ∀ a, net (flow (rowExec F hot x) []) a = 0
  shown : ∀ i x, xs[i]? = some x →
    be.leg vk ⟨x.2.tx, hot, n + i, s.slot, F.commitment x.1.pre, F.commitment x.1.post, F.moves x.1.pre x.1.input⟩ x.2.proof = true

/-- **`K` contending transactions, one after another, are the other accounts' legs and one change of the hot account.** -/
theorem fissioned_subchain_telescopes (F : FissionedChainSpec S I) {cfg : Config} {be : Backend P} {hot : Key} {vk : Digest}
    {floor : Option Digest} : ∀ (xs : List (Row S I × Side P)) {s : L2State} {σ σ' : S} {n : Nat} {l : Ledger},
    get hot s.accounts = some (hotAccount F vk floor σ n) → Chain F σ (xs.map (·.1)) σ' →
    coldAll be s.slot s.accounts (xs.map (·.2)) = some l → Contends F cfg be hot vk s n xs → solvent s.vault = true →
    applyAll cfg be s (xs.map fun x => .exec (rowExec F hot x)) = some { s with
      accounts := put hot (hotAccount F vk floor σ' (n + xs.length)) l
      fees := s.fees + (xs.map (·.2.fee)).sum
      done := (xs.map (·.2.tx)).reverse ++ s.done }
  | [], s, σ, σ', n, l, at_, rows, cold, _, _ => by
    simp only [List.map_nil, coldAll, Option.some.injEq] at cold
    obtain rfl : σ = σ' := rows
    subst cold
    simp only [List.map_nil, applyAll, List.length_nil, Nat.add_zero, List.sum_nil, List.reverse_nil, List.nil_append, put_get at_]
  | (r, x) :: xs, s, σ, σ', n, l, at_, rows, cold, c, backed => by
    obtain ⟨rfl, ⟨guard, post⟩, rest⟩ := rows
    simp only [List.map_cons, coldAll] at cold
    split at cold
    · cases cold
    rename_i l₁ e₁
    have apart := c.apart _ List.mem_cons_self
    have hot₁ : get hot l₁ = some (hotAccount F vk floor r.pre n) := by rw [legAll_other x.cold e₁ apart]; exact at_
    have shown := c.shown 0 (r, x) rfl
    -- The first transaction.
    have legs : legAll be x.tx s.slot s.accounts (rowExec F hot (r, x)).legs = some (put hot (hotAccount F vk floor r.post (n + 1)) l₁) := by
      show legAll be x.tx s.slot s.accounts (x.cold ++ _) = _
      rw [legAll_append _ _ e₁]
      have post : r.post = F.step r.pre r.input := post
      have port := (F.port_step r.pre r.input guard).trans (congrArg F.port post.symm)
      have sol : solvent (F.port r.post) = true := post ▸ F.solvent_step r.pre r.input guard
      simp only [legAll, leg, hot₁, hotAccount, VkAccount.states, VkAccount.after, Nat.add_zero]
      simp only [Nat.add_zero] at shown
      simp only [shown, port, sol, inKey_zero, Bool.and_self, ite_true]
    have one : apply cfg be s (.exec (rowExec F hot (r, x))) = some { s with
        accounts := put hot (hotAccount F vk floor r.post (n + 1)) l₁, fees := s.fees + x.fee, done := x.tx :: s.done } := by
      refine exec_accepts (l := put hot (hotAccount F vk floor r.post (n + 1)) l₁) (c.does _ List.mem_cons_self) ?_ (.inl rfl) List.nodup_nil
        (fun w m => absurd m List.not_mem_nil) legs (c.even _ List.mem_cons_self) backed (.inl rfl)
      have : x.tx ∉ s.done := c.fresh _ List.mem_cons_self
      show s.done.contains x.tx = false
      simpa using this
    -- The rest, from the state it leaves.
    have distinct := c.distinct
    simp only [List.map_cons, List.nodup_cons] at distinct
    have cold' := coldAll_put (hotAccount F vk floor r.post (n + 1)) (xs.map (·.2)) (k := hot) (by rw [hot₁]; rfl)
      (fun y my => by
        obtain ⟨z, mz, rfl⟩ := List.mem_map.1 my
        exact c.apart z (List.mem_cons_of_mem _ mz)) cold
    have ih := fissioned_subchain_telescopes F xs (floor := floor)
      (s := { s with accounts := put hot (hotAccount F vk floor r.post (n + 1)) l₁, fees := s.fees + x.fee, done := x.tx :: s.done })
      (by rw [get_put, ite_eq_left rfl]) rest cold'
      { apart := fun y m => c.apart y (List.mem_cons_of_mem _ m)
        distinct := distinct.2
        fresh := fun y m => by
          simp only [List.mem_cons, not_or]
          exact ⟨fun e => distinct.1 (e ▸ List.mem_map_of_mem (f := fun z : Row S I × Side P => z.2.tx) m), c.fresh y (List.mem_cons_of_mem _ m)⟩
        does := fun y m => c.does y (List.mem_cons_of_mem _ m)
        even := fun y m => c.even y (List.mem_cons_of_mem _ m)
        shown := fun i y h => by
          have := c.shown (i + 1) y (by simpa using h)
          rwa [show n + (i + 1) = n + 1 + i by omega] at this } backed
    simp only [List.map_cons, applyAll, one, ih, put_put, List.length_cons, List.sum_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, Nat.add_assoc, Nat.add_comm 1]

/-- One transaction in the place of all: the other accounts' legs, then one leg of `hot` from the first row's state to the last's. -/
def batchExec (F : FissionedChainSpec S I) (hot : Key) (tx : Digest) (legs : List (Leg P)) (σ' : S) (moved : DeltaVec) (fee : Nat)
    (proof : P) : Exec P :=
  ⟨tx, [], .builtin proof, legs ++ [⟨hot, F.commitment σ', moved, proof, 0⟩], [], fee⟩

/-- **The one transaction leaves the ledger the many do.** `t` is where the kernel is after the one; the many are accepted too, and
end with the same accounts, but for how often `hot` was changed, the same fees and the same vault. -/
theorem fissioned_exec_agrees (F : FissionedChainSpec S I) {cfg : Config} {be : Backend P} {hot : Key} {vk : Digest} {floor : Option Digest}
    {xs : List (Row S I × Side P)} {s t : L2State} {σ σ' : S} {n : Nat} {l : Ledger} {tx : Digest} {legs : List (Leg P)} {moved : DeltaVec} {p : P}
    (at_ : get hot s.accounts = some (hotAccount F vk floor σ n)) (rows : Chain F σ (xs.map (·.1)) σ')
    (cold : coldAll be s.slot s.accounts (xs.map (·.2)) = some l) (c : Contends F cfg be hot vk s n xs) (backed : solvent s.vault = true)
    (same : legs.map effect = ((xs.map (·.2)).flatMap (·.cold)).map effect) (net_ : adjust (F.port σ) (ofDeltas moved) = F.port σ')
    (accepted : apply cfg be s (.exec (batchExec F hot tx legs σ' moved (xs.map (·.2.fee)).sum p)) = some t) :
    t.accounts = put hot (hotAccount F vk floor σ' (n + 1)) l ∧
    applyAll cfg be s (xs.map fun x => .exec (rowExec F hot x)) = some { t with
      accounts := put hot (hotAccount F vk floor σ' (n + xs.length)) l, done := (xs.map (·.2.tx)).reverse ++ s.done } := by
  obtain ⟨_, _, l₀, w, l', hw, hl, _, _, rfl⟩ := clear_some (exec_clears accepted).2
  simp only [batchExec, writeAll, Option.some.injEq, Prod.mk.injEq] at hw
  obtain ⟨rfl, _⟩ := hw
  -- The other legs come first, and leave what they leave in the many.
  have split_ : ∀ (gs : List (Leg P)) {a : Ledger} {g : Leg P}, legAllCfg cfg be tx s.slot a (gs ++ [g]) = some l' →
      ∃ b, legAllCfg cfg be tx s.slot a gs = some b ∧ legCfg cfg be tx s.slot b g = some l' := by
    intro gs
    induction gs with
    | nil =>
      intro a g h
      simp only [List.nil_append, legAllCfg] at h
      split at h
      · cases h
      · rename_i e; exact ⟨a, rfl, by rw [e, ← h]⟩
    | cons g gs ih =>
      intro a g' h
      simp only [List.cons_append, legAllCfg] at h ⊢
      split at h
      · cases h
      · rename_i e; exact ih h
  obtain ⟨b, hb, hh⟩ := split_ legs hl
  have eb : b = l := by rw [legAllCfg_carry legs hb, coldAll_carry _ cold, same]
  subst eb
  have far : ∀ x ∈ xs.map (·.2), hot ∉ x.cold.map (·.key) := fun y my => by
    obtain ⟨z, mz, rfl⟩ := List.mem_map.1 my; exact c.apart z mz
  have hot_ : get hot b = some (hotAccount F vk floor σ n) := by
    have : ∀ (ys : List (Side P)) {a a' : Ledger}, (∀ x ∈ ys, hot ∉ x.cold.map (·.key)) → coldAll be s.slot a ys = some a' → get hot a' = get hot a := by
      intro ys
      induction ys with
      | nil => intro a a' _ h; simp only [coldAll, Option.some.injEq] at h; rw [h]
      | cons y ys ih =>
        intro a a' m h
        simp only [coldAll] at h
        split at h
        · cases h
        · rename_i e
          rw [ih (fun z mz => m z (List.mem_cons_of_mem _ mz)) h, legAll_other y.cold e (m y List.mem_cons_self)]
    rw [this _ far cold]; exact at_
  obtain ⟨v, hv, _, _, rfl⟩ := legCfg_some hh
  obtain rfl := Account.vk.inj (Option.some.inj (hot_.symm.trans hv))
  refine ⟨?_, ?_⟩
  · simp only [VkAccount.after, hotAccount, net_, Nat.add_zero]
  · rw [fissioned_subchain_telescopes F xs at_ rows cold c backed]
    rfl

/-! ## A constant-product pool -/

/-- Amounts are below this. -/
def lim : Nat := 2 ^ 62
/-- Rates are parts of this many. -/
def parts : Nat := 10000

structure Rate where
  num : Nat
  cap : Nat

/-- The pool's fee, in lamports, and the token's transfer fee. -/
structure Terms where
  fee : Rate
  transfer : Rate

/-- The reserves; beside them what the fees and the token's transfer fees came to, which the pool holds apart. -/
@[ext] structure Pool where
  lamports : Nat
  tokens : Nat
  fees : Nat
  withheld : Nat
  deriving DecidableEq

structure Order where
  /-- Tokens for lamports; otherwise lamports for tokens. -/
  sell : Bool
  amount : Nat
  /-- The least its owner takes. -/
  least : Nat

/-- The fee on `n`: rounded up, up to the cap. -/
def Rate.of (r : Rate) (n : Nat) : Nat := min ((n * r.num + (parts - 1)) / parts) r.cap

/-- One side of the pool: a reserve and what is held apart of the same asset. -/
@[ext] structure Half where
  reserve : Nat
  apart : Nat

def Half.held (h : Half) : Nat := h.reserve + h.apart

/-- What `n` more of `a` buy of `b`: rounded down. -/
def quote (a b n : Nat) : Nat := b * n / (a + n)

/-- An order of `n` into `a` and out of `b`: both sides after, and what is paid, `0` when it is not filled. -/
def trade (into out_of : Rate) (a b : Half) (n least : Nat) : Half × Half × Nat :=
  let i := into.of n
  let q := quote a.reserve b.reserve (n - i)
  let o := out_of.of q
  if a.held + n < lim ∧ least ≤ q - o ∧ q - o ≠ 0 then (⟨a.reserve + (n - i), a.apart + i⟩, ⟨b.reserve - q, b.apart + o⟩, q - o)
  else (a, b, 0)

def Pool.sol (p : Pool) : Half := ⟨p.lamports, p.fees⟩
def Pool.token (p : Pool) : Half := ⟨p.tokens, p.withheld⟩
def Pool.of (x y : Half) : Pool := ⟨x.reserve, y.reserve, x.apart, y.apart⟩

/-- **The pool's answer to an order**: the pool after, and what the owner is paid. -/
def fill (t : Terms) (p : Pool) (o : Order) : Pool × Nat :=
  if o.sell then
    let r := trade t.transfer t.fee p.token p.sol o.amount o.least
    (.of r.2.1 r.1, r.2.2)
  else
    let r := trade t.fee t.transfer p.sol p.token o.amount o.least
    (.of r.1 r.2.1, r.2.2)

/-! ### The divisions a lane checks -/

/-- `q` is `n / d`, with a remainder. -/
def Divides (n d q : Nat) : Prop := ∃ r, q * d + r = n ∧ r < d
/-- `u` is `n / parts` rounded up. -/
def Covers (n u : Nat) : Prop := ∃ s, n + s = u * parts ∧ s < parts

theorem Divides.eq {n d q : Nat} (h : Divides n d q) : q = n / d := by
  obtain ⟨r, rfl, lt⟩ := h
  rw [Nat.mul_comm q d, Nat.mul_add_div (by omega), Nat.div_eq_of_lt lt, Nat.add_zero]

theorem Covers.eq {n u : Nat} (h : Covers n u) : u = (n + (parts - 1)) / parts := by
  obtain ⟨s, e, lt⟩ := h
  refine Divides.eq ⟨parts - 1 - s, ?_, ?_⟩ <;> (unfold parts at *; omega)

/-- What a lane checks of the advice `u`, `q`, `v` for an order of `n` into the reserve `a` and out of `b`. -/
structure Cert (into out_of : Rate) (a b n u q v : Nat) : Prop where
  fee_in : Covers (n * into.num) u
  quoted : Divides (b * (n - min u into.cap)) (a + (n - min u into.cap)) q
  fee_out : Covers (q * out_of.num) v

/-- **A lane's certificate is of `fill`'s own numbers**: the advice is the only one there is. -/
theorem cpmm_fission_lane_sound {into out_of : Rate} {a b n u q v : Nat} (h : Cert into out_of a b n u q v) :
    min u into.cap = into.of n ∧ q = quote a b (n - into.of n) ∧ min v out_of.cap = out_of.of q := by
  have i : min u into.cap = into.of n := by unfold Rate.of; rw [← h.fee_in.eq]
  have q' := h.quoted.eq
  rw [i] at q'
  exact ⟨i, q', by unfold Rate.of; rw [← h.fee_out.eq]⟩

/-- The rounded-up quotient `(n + (parts - 1)) / parts` satisfies `Covers`. -/
theorem covers_ceil (n : Nat) : Covers n ((n + (parts - 1)) / parts) := by
  refine ⟨parts - 1 - (n + (parts - 1)) % parts, ?_, ?_⟩ <;> (unfold parts at *; omega)

/-- Executable check for `Covers`. -/
def checkCovers (n u : Nat) : Bool :=
  decide (n ≤ u * parts) && decide (u * parts - n < parts)

theorem checkCovers_ok {n u : Nat} (h : checkCovers n u = true) : Covers n u := by
  simp only [checkCovers, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨u * parts - n, (by omega), h.2⟩

theorem covers_eq_of_check {n u : Nat} (h : checkCovers n u = true) :
    u = (n + (parts - 1)) / parts :=
  (checkCovers_ok h).eq

/-- Executable check for `Divides`. -/
def checkDivides (n d q : Nat) : Bool :=
  decide (q * d ≤ n) && decide (n - q * d < d)

theorem checkDivides_ok {n d q : Nat} (h : checkDivides n d q = true) : Divides n d q := by
  simp only [checkDivides, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨n - q * d, (by omega), h.2⟩

/-- Executable check for a lane's advice certificate `Cert`. -/
def checkCert (into out_of : Rate) (a b n u q v : Nat) : Bool :=
  checkCovers (n * into.num) u &&
  checkDivides (b * (n - min u into.cap)) (a + (n - min u into.cap)) q &&
  checkCovers (q * out_of.num) v

theorem checkCert_ok {into out_of : Rate} {a b n u q v : Nat}
    (h : checkCert into out_of a b n u q v = true) :
    Cert into out_of a b n u q v := by
  simp only [checkCert, Bool.and_eq_true] at h
  exact ⟨checkCovers_ok h.1.1, checkDivides_ok h.1.2, checkCovers_ok h.2⟩

/-- Canonical advice from `Rate.of` and `quote` satisfies `Cert` whenever the post-fee denominator is positive. -/
theorem cert_of_quote (into out_of : Rate) (a b n : Nat) (hpos : 0 < a + (n - into.of n)) :
    let u := (n * into.num + (parts - 1)) / parts
    let q := quote a b (n - into.of n)
    let v := (q * out_of.num + (parts - 1)) / parts
    Cert into out_of a b n u q v := by
  refine ⟨covers_ceil _, ?_, covers_ceil _⟩
  exact ⟨(b * (n - into.of n)) % (a + (n - into.of n)), by
    rw [show min ((n * into.num + (parts - 1)) / parts) into.cap = into.of n from rfl]
    unfold quote
    rw [Nat.mul_comm _ (a + (n - into.of n))]
    exact Nat.div_add_mod _ _,
    Nat.mod_lt _ hpos⟩

theorem cpmm_fission_lane_of_check {into out_of : Rate} {a b n u q v : Nat}
    (h : checkCert into out_of a b n u q v = true) :
    min u into.cap = into.of n ∧ q = quote a b (n - into.of n) ∧ min v out_of.cap = out_of.of q :=
  cpmm_fission_lane_sound (checkCert_ok h)

/-! ### What a trade does -/

theorem Rate.of_le {r : Rate} (h : r.num ≤ parts) (n : Nat) : r.of n ≤ n := by
  refine Nat.le_trans (Nat.min_le_left _ _) ?_
  have : n * r.num ≤ n * parts := Nat.mul_le_mul_left n h
  unfold parts at *; omega

theorem quote_le (a b n : Nat) : quote a b n ≤ b := by
  unfold quote
  by_cases h : a + n = 0
  · rw [h, Nat.div_zero]; exact Nat.zero_le _
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right b (by omega))

/-- What the pool has more of on one side it was given, and what it has less of on the other it paid. -/
theorem trade_held {into out_of : Rate} (hi : into.num ≤ parts) (ho : out_of.num ≤ parts) (a b : Half) (n least : Nat) :
    let r := trade into out_of a b n least
    if r.2.2 = 0 then r = (a, b, 0) else r.1.held = a.held + n ∧ r.2.1.held + r.2.2 = b.held ∧ a.held + n < lim ∧ least ≤ r.2.2 := by
  have h₁ := Rate.of_le hi n
  have h₂ := quote_le a.reserve b.reserve (n - into.of n)
  have h₃ := Rate.of_le ho (quote a.reserve b.reserve (n - into.of n))
  simp only [trade]
  split
  · rename_i c
    rw [ite_eq_right c.2.2]
    simp only [Half.held] at *
    exact ⟨by omega, by omega, c.1, c.2.1⟩
  · simp

/-- The product of the reserves does not fall. -/
theorem trade_monotone (into out_of : Rate) (a b : Half) (n least : Nat) :
    a.reserve * b.reserve ≤ (trade into out_of a b n least).1.reserve * (trade into out_of a b n least).2.1.reserve := by
  simp only [trade]
  split
  · generalize n - into.of n = m
    have h : quote a.reserve b.reserve m * (a.reserve + m) ≤ b.reserve * m := Nat.div_mul_le_self _ _
    generalize quote a.reserve b.reserve m = q at h ⊢
    show _ ≤ (a.reserve + m) * (b.reserve - q)
    rw [Nat.mul_sub, Nat.add_mul, Nat.mul_comm (a.reserve + m) q, Nat.mul_comm m b.reserve]
    omega
  · exact Nat.le_refl _

/-! ### A pool's batch -/

/-- What the pool's account holds of an asset beside lamports. -/
def Pool.port (asset : Asset) (p : Pool) : Balances := [(native, (p.sol.held : Int)), (asset, (p.token.held : Int))]

structure Terms.Ok (t : Terms) : Prop where
  fee : t.fee.num ≤ parts
  transfer : t.transfer.num ≤ parts

structure Pool.Ok (p : Pool) : Prop where
  sol : p.sol.held < lim
  token : p.token.held < lim

/-- What the owner of an order gains: lamports and tokens. -/
def gains (o : Order) (paid : Nat) : Int × Int :=
  if paid = 0 then (0, 0) else if o.sell then ((paid : Int), -(o.amount : Int)) else (-(o.amount : Int), (paid : Int))

/-- **An order moves between its owner and the pool, and nowhere else**; and a filled one pays what its owner takes. -/
theorem fill_moves {t : Terms} (ht : t.Ok) (p : Pool) (o : Order) :
    ((fill t p o).1.sol.held : Int) = p.sol.held - (gains o (fill t p o).2).1 ∧
    ((fill t p o).1.token.held : Int) = p.token.held - (gains o (fill t p o).2).2 := by
  cases h : o.sell with
  | true =>
    have := trade_held ht.transfer ht.fee p.token p.sol o.amount o.least
    simp only [fill, h, ite_true, gains]
    generalize trade t.transfer t.fee p.token p.sol o.amount o.least = r at this ⊢
    obtain ⟨a, b, n⟩ := r
    simp only [Pool.of, Pool.sol, Pool.token, Half.held] at this ⊢
    split at this
    · rename_i z; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl, _⟩ := this; simp [z]
    · rename_i z; simp only [z, ite_false]; omega
  | false =>
    have := trade_held ht.fee ht.transfer p.sol p.token o.amount o.least
    simp only [fill, h, Bool.false_eq_true, ite_false, gains]
    generalize trade t.fee t.transfer p.sol p.token o.amount o.least = r at this ⊢
    obtain ⟨a, b, n⟩ := r
    simp only [Pool.of, Pool.sol, Pool.token, Half.held] at this ⊢
    split at this
    · rename_i z; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl, _⟩ := this; simp [z]
    · rename_i z; simp only [z, ite_false]; omega

/-- An order that is not filled leaves the pool as it was, and a filled one pays at least what its owner takes. -/
theorem fill_least {t : Terms} (ht : t.Ok) (p : Pool) (o : Order) :
    ((fill t p o).2 = 0 → (fill t p o).1 = p) ∧ ((fill t p o).2 ≠ 0 → o.least ≤ (fill t p o).2) := by
  cases h : o.sell with
  | true =>
    have := trade_held ht.transfer ht.fee p.token p.sol o.amount o.least
    simp only [fill, h, ite_true]
    generalize trade t.transfer t.fee p.token p.sol o.amount o.least = r at this ⊢
    obtain ⟨a, b, n⟩ := r
    dsimp only at this ⊢
    refine ⟨fun z => ?_, fun z => ?_⟩
    · rw [ite_eq_left z] at this; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl, _⟩ := this; rfl
    · rw [ite_eq_right z] at this; exact this.2.2.2
  | false =>
    have := trade_held ht.fee ht.transfer p.sol p.token o.amount o.least
    simp only [fill, h, Bool.false_eq_true, ite_false]
    generalize trade t.fee t.transfer p.sol p.token o.amount o.least = r at this ⊢
    obtain ⟨a, b, n⟩ := r
    dsimp only at this ⊢
    refine ⟨fun z => ?_, fun z => ?_⟩
    · rw [ite_eq_left z] at this; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl, _⟩ := this; rfl
    · rw [ite_eq_right z] at this; exact this.2.2.2

theorem fill_ok {t : Terms} (ht : t.Ok) {p : Pool} (hp : p.Ok) (o : Order) : (fill t p o).1.Ok := by
  obtain ⟨hs, hk⟩ := hp
  cases h : o.sell with
  | true =>
    have := trade_held ht.transfer ht.fee p.token p.sol o.amount o.least
    simp only [fill, h, ite_true]
    generalize trade t.transfer t.fee p.token p.sol o.amount o.least = r at this ⊢
    obtain ⟨a, b, n⟩ := r
    dsimp only at this ⊢
    split at this
    · simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl, _⟩ := this; exact ⟨hs, hk⟩
    · refine ⟨?_, ?_⟩ <;> simp only [Pool.of, Pool.sol, Pool.token, Half.held] at * <;> omega
  | false =>
    have := trade_held ht.fee ht.transfer p.sol p.token o.amount o.least
    simp only [fill, h, Bool.false_eq_true, ite_false]
    generalize trade t.fee t.transfer p.sol p.token o.amount o.least = r at this ⊢
    obtain ⟨a, b, n⟩ := r
    dsimp only at this ⊢
    split at this
    · simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl, _⟩ := this; exact ⟨hs, hk⟩
    · refine ⟨?_, ?_⟩ <;> simp only [Pool.of, Pool.sol, Pool.token, Half.held] at * <;> omega

/-- The movements of a leg that takes the pool from `p` to `q`. -/
def movesTo (asset : Asset) (p q : Pool) : DeltaVec :=
  [⟨native, BitVec.ofInt 64 ((q.sol.held : Int) - p.sol.held)⟩, ⟨asset, BitVec.ofInt 64 ((q.token.held : Int) - p.token.held)⟩]

theorem toInt_diff {a b : Nat} (ha : a < lim) (hb : b < lim) : (BitVec.ofInt 64 ((a : Int) - b)).toInt = (a : Int) - b := by
  unfold lim at *
  rw [BitVec.toInt_ofInt, Int.bmod_def]; omega

/-- The leg leaves the account with what the pool after it holds. -/
theorem port_movesTo {asset : Asset} (other : asset ≠ native) {p q : Pool} (hp : p.Ok) (hq : q.Ok) :
    adjust (p.port asset) (ofDeltas (movesTo asset p q)) = q.port asset := by
  have h₁ := toInt_diff hq.sol hp.sol
  have h₂ := toInt_diff hq.token hp.token
  simp only [adjust, ofDeltas, movesTo, List.map_cons, List.map_nil, h₁, h₂, List.foldl_cons, List.foldl_nil, Pool.port, bump, ite_true,
    ite_eq_right (Ne.symm other)]
  rw [show (p.sol.held : Int) + (q.sol.held - p.sol.held) = q.sol.held by omega,
    show (p.token.held : Int) + (q.token.held - p.token.held) = q.token.held by omega]

/-- **The pool's path summary.** Both of its branches, a filled order and one that is not, are one step. -/
def cpmmSpec (commit : Pool → Digest) (asset : Asset) (other : asset ≠ native) (t : Terms) (ht : t.Ok) : FissionedChainSpec Pool Order where
  guard p _ := p.Ok
  step p o := (fill t p o).1
  commitment := commit
  port := Pool.port asset
  moves p o := movesTo asset p (fill t p o).1
  port_step p o h := port_movesTo other h (fill_ok ht h o)
  solvent_step p o _ := by simp [solvent, Pool.port]

/-- The orders of a batch, one after another: the pool after them, and each with what it was paid. -/
def fills (t : Terms) : Pool → List Order → Pool × List (Order × Nat)
  | p, [] => (p, [])
  | p, o :: os =>
    let r := fills t (fill t p o).1 os
    (r.1, (o, (fill t p o).2) :: r.2)

/-- The lanes of a batch. -/
def rows (t : Terms) : Pool → List Order → List (Row Pool Order)
  | _, [] => []
  | p, o :: os => ⟨p, o, (fill t p o).1⟩ :: rows t (fill t p o).1 os

theorem rows_chain {commit : Pool → Digest} {asset : Asset} {other : asset ≠ native} {t : Terms} (ht : t.Ok) : ∀ (os : List Order) {p : Pool},
    p.Ok → Chain (cpmmSpec commit asset other t ht) p (rows t p os) (fills t p os).1
  | [], _, _ => rfl
  | o :: os, _, hp => ⟨rfl, ⟨hp, rfl⟩, rows_chain ht os (fill_ok ht hp o)⟩

theorem fills_ok {t : Terms} (ht : t.Ok) : ∀ (os : List Order) {p : Pool}, p.Ok → (fills t p os).1.Ok
  | [], _, h => h
  | o :: os, _, h => fills_ok ht os (fill_ok ht h o)

/-- What the owners of the orders gain, as balances. -/
def ownersGain (asset : Asset) (l : List (Order × Nat)) : Balances :=
  l.flatMap fun x => [(native, (gains x.1 x.2).1), (asset, (gains x.1 x.2).2)]

/-- **Nothing is made**: of every asset, the pool's account and the orders' owners have together after a batch what they had
before. -/
theorem cpmm_fission_zero_inflation {t : Terms} (ht : t.Ok) (asset a : Asset) : ∀ (os : List Order) (p : Pool),
    net ((fills t p os).1.port asset) a + net (ownersGain asset (fills t p os).2) a = net (p.port asset) a
  | [], p => by simp [fills, ownersGain, net]
  | o :: os, p => by
    have ih := cpmm_fission_zero_inflation ht asset a os (fill t p o).1
    obtain ⟨h₁, h₂⟩ := fill_moves ht p o
    simp only [fills, ownersGain, List.flatMap_cons, net_append] at ih ⊢
    simp only [Pool.port, net] at ih ⊢
    split <;> split <;> simp_all <;> omega

/-- **The product of the reserves never falls over a batch.** -/
theorem cpmm_fission_k_monotone (t : Terms) : ∀ (os : List Order) (p : Pool),
    p.lamports * p.tokens ≤ (fills t p os).1.lamports * (fills t p os).1.tokens
  | [], _ => Nat.le_refl _
  | o :: os, p => by
    refine Nat.le_trans ?_ (cpmm_fission_k_monotone t os (fill t p o).1)
    unfold fill
    split
    · have := trade_monotone t.transfer t.fee p.token p.sol o.amount o.least
      rw [Nat.mul_comm p.token.reserve, Nat.mul_comm (trade _ _ _ _ _ _).1.reserve] at this
      exact this
    · exact trade_monotone t.fee t.transfer p.sol p.token o.amount o.least

/-! ## Examples, and what is refused -/

namespace Example

def usd : Asset := 7#64
theorem other : usd ≠ native := by decide
/-- 30 parts in 10,000 for the pool; one in a hundred for the token, up to 5,000. -/
def terms : Terms := ⟨⟨30, lim⟩, ⟨100, 5000⟩⟩
theorem terms_ok : terms.Ok := ⟨by decide, by decide⟩
def pool : Pool := ⟨1000000, 3000000, 0, 0⟩
def commit (p : Pool) : Digest := BitVec.ofNat 400 (p.lamports + 2 ^ 64 * p.tokens + 2 ^ 128 * p.fees + 2 ^ 192 * p.withheld)
def F : FissionedChainSpec Pool Order := cpmmSpec commit usd other terms terms_ok

/-- 10,000 lamports for what they buy; the same for more than they buy; 5,000 tokens for lamports. -/
def buy : Order := ⟨false, 10000, 1⟩
def probe : Order := ⟨false, 10000, 40000⟩
def sale : Order := ⟨true, 5000, 1⟩

theorem fills_eq : (fills terms pool [buy, probe, sale]).2.map (·.2) = [29317, 0, 1674] := by kernel_decide

/-! The kernel on a pool and three owners: the three transactions, and the one. -/

def hot : Key := 0xb0#400
def user (i : Nat) : Key := BitVec.ofNat 400 (i + 1)
def vkAny : Digest := 12#400
def be : Backend Unit where
  builtin _ _ := false
  bytecode _ _ := false
  leg vk _ _ := vk == vkAny
  handover _ _ _ _ _ _ := false
  floor _ _ _ := false

def cfg : Config where
  bridged _ := true
  assetOf _ := 0#64
  deposits := []
  empty := 0#400
  names tx := some (if tx = 9#400 then [user 0, user 1, user 2, hot] else [hot])
  handoverTx _ _ _ := 0#400
  home vk _ _ _ := vk

def start : L2State where
  accounts := [(user 0, .vk ⟨vkAny, none, 0#400, [(native, 50000), (usd, 9000)], 4⟩), (hot, hotAccount F vkAny none pool 7),
    (user 1, .vk ⟨vkAny, none, 0#400, [(native, 50000)], 0⟩), (user 2, .vk ⟨vkAny, none, 0#400, [(native, 50000), (usd, 9000)], 2⟩)]
  registry := []
  vault := []
  fees := 0
  inbox := 0
  done := []
  bondPool := 0
  slot := 9

/-- The leg of owner `i` by an order that was paid `n`, with a fee of 5 lamports. -/
def owner (i : Nat) (o : Order) (n : Nat) : Leg Unit :=
  ⟨user i, 0#400, [⟨native, BitVec.ofInt 64 ((gains o n).1 - 5)⟩, ⟨usd, BitVec.ofInt 64 (gains o n).2⟩], (), 0⟩

def orders : List Order := [buy, probe, sale]
def legs : List (Leg Unit) := [owner 0 buy 29317, owner 1 probe 0, owner 2 sale 1674]
def sides : List (Side Unit) := (legs.zipIdx 100).map fun x => ⟨BitVec.ofNat 400 x.2, [x.1], 5, ()⟩
def last : Pool := (fills terms pool orders).1

/-- Both are accepted; the accounts are the same but for the pool's nonce, `10` after three legs and `8` after one. -/
theorem both_run :
    let many := applyAll cfg be start (((rows terms pool orders).zip sides).map fun x => .exec (rowExec F hot x))
    let one := apply cfg be start (.exec (batchExec F hot 9#400 legs last (movesTo usd pool last) 15 ()))
    many.map (·.fees) = some 15 ∧ one.map (·.fees) = some 15 ∧
    many.map (put hot (hotAccount F vkAny none last 0) ·.accounts) = one.map (put hot (hotAccount F vkAny none last 0) ·.accounts) ∧
    many.bind (get hot ·.accounts) = some (hotAccount F vkAny none last 10) ∧
    one.bind (get hot ·.accounts) = some (hotAccount F vkAny none last 8) := by kernel_decide

/-- **A remainder that is not below the divisor hides a unit.** A quote one short has the division's equation, and one unit over
has it modulo `2^128`; neither is a certificate. -/
#tooth tooth_rounding_theft :
    (∃ r, 29613 * 1009970 + r = 3000000 * 9970 ∧ 1009970 ≤ r) ∧ ¬ Divides (3000000 * 9970) 1009970 29613 ∧
    (∃ r, (29615 * 1009970 + r) % 2 ^ 128 = 3000000 * 9970 ∧ 1009970 ≤ r) ∧ ¬ Divides (3000000 * 9970) 1009970 29615 := by
  refine ⟨⟨3000000 * 9970 - 29613 * 1009970, by decide, by decide⟩, fun h => absurd h.eq (by decide),
    ⟨2 ^ 128 + 3000000 * 9970 - 29615 * 1009970, by decide, by decide⟩, fun h => absurd h.eq (by decide)⟩

/-- **An order paid less than its owner takes.** The lane that fills it is not the pool's step, though it is the step of the order
without its limit. -/
#tooth tooth_slippage_guard_bypassed :
    Row.Ok F ⟨pool, { probe with least := 1 }, (fill terms pool buy).1⟩ ∧ ¬ Row.Ok F ⟨pool, probe, (fill terms pool buy).1⟩ :=
  ⟨⟨⟨by decide, by decide⟩, by show (fill terms pool buy).1 = (fill terms pool _).1; kernel_decide⟩,
    fun h => absurd h.2 (by show (fill terms pool buy).1 ≠ (fill terms pool probe).1; kernel_decide)⟩

/-- **A lane on reserves that are gone.** Two lanes each good by itself, both from the first pool, sell at the first price twice; the
link of adjacent lanes refuses them, and the second order is paid less by the pool there is. -/
#tooth tooth_stale_reserves_spliced :
    let r : Row Pool Order := ⟨pool, buy, (fill terms pool buy).1⟩
    r.Ok F ∧ ¬ Linked [r, r] ∧ (fill terms (fill terms pool buy).1 buy).2 < (fill terms pool buy).2 :=
  ⟨⟨⟨by decide, by decide⟩, rfl⟩, fun h => absurd h.1 (by kernel_decide), by kernel_decide⟩

/-- **An order that is not filled takes a unit of the reserves with it.** -/
#tooth tooth_probe_moves_the_reserves :
    (fill terms pool probe).2 = 0 ∧ ¬ Row.Ok F ⟨pool, probe, { pool with tokens := pool.tokens - 1 }⟩ :=
  ⟨by kernel_decide, fun h => absurd h.2 (by show _ ≠ (fill terms pool probe).1; kernel_decide)⟩

end Example

#assert_std_axioms fissioned_subchain_telescopes fissioned_exec_agrees chain_of_linked rows_chain cpmm_fission_lane_sound fill_moves fill_least
  cpmm_fission_zero_inflation cpmm_fission_k_monotone cpmmSpec Example.both_run Example.fills_eq Example.tooth_rounding_theft
  Example.tooth_slippage_guard_bypassed Example.tooth_stale_reserves_spliced Example.tooth_probe_moves_the_reserves
  buildRows_linked Chain.linked buildRows_chain covers_ceil checkCovers_ok covers_eq_of_check checkDivides_ok
  checkCert_ok cert_of_quote cpmm_fission_lane_of_check

end PanZk.Zkvm.ProofFission
