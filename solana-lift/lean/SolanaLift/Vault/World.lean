-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Crosses
import SolanaLift.Vault.Claims
import SolanaLift.Vault.Home
import SolanaLift.Vault.Lands
import SolanaLift.Vault.Leaves
import SolanaLift.Vault.Resolves
import SolanaLift.Vault.Returned
import SolanaLift.Vault.Sends
import SolanaLift.Vault.Settles

/-!
# Whatever anybody sends

The instructions of the deployed program are its table, `handlers`: `vault_ran` says that a success of the file is one of them, so there is no other thing that a transaction can have the program do.
`vaultAt` says for each which of its accounts is the vault, and `the_table_is_whole` that none is left out: with a handler added to the program and not here, this file does not check.

* `Refines`: a handler that goes through leaves the vault's account a port of the model that one instruction of the model leads to (`Acts`), or the one it was.
* `any_run_is_the_models`: when every handler with a vault refines, so does the file, whoever sent what.
* `Lives`: the life of a vault's account on Solana. It is opened; then runs of the file, by anybody, and whatever else happens there, which leaves its data and takes no lamports of it, for only the
  program that owns an account does either (`Svm.SlotBank.commit_changed`).
* `whatever_anybody_sends`: at each moment of such a life the account is a port that the model's instructions led to (`Since`). So what `Boundary` proves of those holds of it: solvency, that nothing is
  paid twice, and that an entry is taken or returned in time.

Every handler has its proof here (`every_instruction`): `owed`, which is computed from the table, is empty. So `the_vault_is_the_models` has no premise about any of them.

`Lives` has two premises that nobody proves here. `Lives.other`: what the runtime does to an account that is not run on. And, in `Lives.ran`, `asks`: what a handler takes for granted of the other accounts
it is given, that a record of this program is the port's. The stronger the `asks` that a handler's proof needs, the fewer lives this is about, so what has to be shown of it is that the program's own
writes, and the addresses that it asks for, bring it about.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-! ## The table -/

/-- Which account the vault is, for each instruction; none where it takes none. -/
def vaultAt : List (Nat × Option Nat) := [
  (Life.opOpen, some 1), (Life.opDeposit, some 1), (Settle.opSettle, some 1), (Life.opClaim, some 0), (Life.opHandOff, some 0),
  (Settle.opCheckClose, none), (Settle.opFlows, some 1), (Settle.opCheckSettle, some 1),
  (Life.opFreeze, some 0), (Life.opReclaim, some 0), (Life.opEscape, some 1), (Life.opDepositClose, some 0), (Life.opPost, some 1), (Settle.opTakeCheck, none),
  (OrderFill.opFill, some 1), (OrderFill.opExpire, some 1), (SealedQueue.opSeal, some 1), (SealedQueue.opResolve, some 0),
  (Crossing.opTake, some 4), (Crossing.opSeal, some 3), (Crossing.opLand, some 1), (Crossing.opBack, none), (Crossing.opEscape, some 1), (Crossing.opReclaim, some 0)]

/-- **Every instruction of the program is there, and no other.** -/
theorem the_table_is_whole : vaultAt.map (·.1) = handlers.map (·.1) := by decide

/-! ## One instruction -/

section
variable {M : Type} (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (S : Runtime)

/-- What a handler may ask of the accounts beside the vault: that the records of this program are what it wrote. `P` is the port, `g` the memory, `c` the number of the accounts at `A`, and the
instruction's data and the program's address are at `D` and `D + l`. -/
abbrev Asks := Port → GuestMem → Nat → (Nat → Nat) → Nat → Nat → Prop

/-- The runtime tells no other slot than this one. -/
def Tells (S : Runtime) (now : Nat) : Prop := ∀ t, Clock S t → t = now

/-- What is so of every port that this program's instructions lead to: its entries are of something, and what was shown of an account that holds for others is of accounts that came home. -/
abbrev Mine (P : Port) : Prop := Some_ P ∧ Crossing.Shown P

/-- **The handler is the model's**: it goes through, as the instruction `op`, from accounts as the runtime gives them, the vault being the port `P`, to which the model's instructions led and whose entries
are of something each; then the vault's account is such a port after it, to which one more leads from `P` in the slot that the runtime told, or `P`. -/
def Refines (asks : Asks) (op i : Nat) (s : Stm) : Prop :=
  ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → wd g tagAt = some (.ofNat op) → s.eval S statements (n + 1) 1 g = .ok g' → ∀ {P : Port} {rent slot now : Nat},
    slot ≤ now → Tells S now → Since H Q N vault slot P → Mine P → Held P rent g (A i) → asks P g c A D l →
      (∃ P' ps, (P' = P ∨ Acts H Q N vault now P ps P') ∧ Mine P' ∧ Held P' rent g' (A i)) ∧ TagSame g g'

/-- The instructions that have a vault which was open before: all with a vault but `OPEN`. -/
def onVault : List (Nat × Nat) := vaultAt.filterMap fun (op, i) => if op = Life.opOpen then none else i.map (op, ·)

theorem onVault_there : ∀ x ∈ onVault, ∃ s, (x.1, s) ∈ handlers := by
  have : onVault.all (fun x => (handlers.map (·.1)).contains x.1) = true := by decide
  intro x hx
  have := List.all_eq_true.mp this x hx
  obtain ⟨y, hy, e⟩ := List.mem_map.1 (List.contains_iff_mem.1 this)
  exact ⟨y.2, by rw [← e]; exact hy⟩

variable {H Q N vault S}

/-- **Whatever is sent.** A run of the deployed file that ends with success, from whatever input, was of one of its instructions; and if that has a vault that is the port `P`, the vault's account is a port
that one instruction of the model leads to, or `P`. -/
theorem any_run_is_the_models {asks : Asks} (all : ∀ op i s, (op, i) ∈ onVault → (op, s) ∈ handlers → Refines H Q N vault S asks op i s) {out : Assembled} (b : build = .ok out) {h : SyscallHandler}
    (hS : Answers h S) {vm v : VmState} (V : Entry vm) (F : Flat vm.mem) {k : Nat} (e : runFuel out.prog h k vm = .halt .ok v) :
    ∃ m c A L D l, Began vm.mem m c A L D l ∧ ∃ op, op ∈ vaultAt.map (·.1) ∧ (at_ tagAt).val m = some (.ofNat op) ∧
      ∀ i, (op, i) ∈ onVault → ∀ {P : Port} {rent slot now : Nat}, slot ≤ now → Tells S now → Since H Q N vault slot P → Mine P → Held P rent m (A i) → asks P m c A D l →
        ∃ P' ps, (P' = P ∨ Acts H Q N vault now P ps P') ∧ Mine P' ∧ Held P' rent v.mem (A i) := by
  obtain ⟨n, m, c, A, L, D, l, B, x, hx, t, m', r, fin⟩ := vault_began b hS V F e
  refine ⟨m, c, A, L, D, l, B, x.1, by rw [the_table_is_whole]; exact List.mem_map_of_mem hx, t, fun i hi P rent slot now on clk since pos hV q => ?_⟩
  cases n with
  | zero => cases r
  | succ n =>
    rw [at_val] at t
    obtain ⟨⟨P', ps, a, some_, held⟩, kept⟩ := all x.1 i x.2 hi hx B t r on clk since pos hV q
    rw [fin (by rw [at_val]; exact kept _ t)]
    exact ⟨P', ps, a, some_, held⟩

/-! ## Those that are proved -/

open Life Settle in
/-- **What the instructions below take for granted** of the accounts beside the vault, each for itself: that the runtime gave different accounts where it says so, that a record of this program is the port's
(at its address, for a deposit, a batch or the places paid), and, where a path is shown to an exit, that among what was hashed on it and in the batch's own tree no two inputs have one digest. `K` is the hash of the runtime, `Q` the blocks that the ledger hashed. -/
structure Fit (Q : Asked) (S : Runtime) (K : List UInt8 → Nat → UInt64) (P : Port) (g : GuestMem) (c : Nat) (A : Nat → Nat) (D l : Nat) : Prop where
  /-- Slots are far from the largest word. -/
  time : Slots S P
  deposit : wd g tagAt = some (.ofNat Life.opDeposit) → Whole g D l ∧ ∀ i j, i < 4 → j < 4 → i ≠ j → A i ≠ A j
  fill : wd g tagAt = some (.ofNat OrderFill.opFill) → Whole g D l ∧ ∀ i j, i < 5 → j < 5 → i ≠ j → A i ≠ A j
  close : wd g tagAt = some (.ofNat Life.opDepositClose) → c = 3 → Same 3 A id
  reclaim : wd g tagAt = some (.ofNat Life.opReclaim) → (∃ who, (who = id ∨ who = payerToo) ∧ Same 4 A who) ∧
    ((∀ j, j < 4 → ∀ x, wd g (A 1 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y) → ∀ i, dw g (A 1) dIndex = some i → IsEntry P g (A 1) i.toNat) ∧
    (∃ i, dw g (A 1) dIndex = some i) ∧ (∃ x : Nat → UInt64, ∀ j, j < 4 → wd g (A 2 + (aKey + 8 * j)) = some (x j)) ∧ ∃ y, wd g (A 2 + aLamports) = some y
  crossed : wd g tagAt = some (.ofNat Crossing.opReclaim) →
    ((∀ j, j < 4 → ∀ x, wd g (A 1 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y) → ∀ i, dw g (A 1) dIndex = some i → IsEntry P g (A 1) i.toNat) ∧
    ∃ i, dw g (A 1) dIndex = some i
  land : wd g tagAt = some (.ofNat Crossing.opLand) → 6 ≤ c → Whole g D l ∧ (∃ who, (who = id ∨ who = landerToo) ∧ SameOf Ks A who) ∧ Paid P g (A 1) ∧ ∃ (first : Nat) (es : List Exit),
    ((∀ j, j < 4 → ∀ x, wd g (A 2 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y) →
      Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQBATCH", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 8 (wAt g (.ofNat (D + Crossing.cSeq)))] (dgOf g (.ofNat (A 2 + aKey))) →
      IsBatch K P g (A 2) (dgOf g (.ofNat (A 1 + aKey))) (wAt g (.ofNat (D + Crossing.cSeq))) first es) ∧
    ∀ i to, to = dgOf g (.ofNat (A 4 + aKey)) ∨ to = dgOf g (.ofNat (A 5 + aKey)) → ¬ Collides K (dgOf g (.ofNat (A 1 + aKey))) (wAt g (.ofNat (D + Crossing.cSeq))) es (sibsOf g D) i (claimExit g D to)
  home : wd g tagAt = some (.ofNat Crossing.opEscape) → 7 ≤ c → Crossing.HomeFit Q S P g c A D l
  claim : wd g tagAt = some (.ofNat Life.opClaim) → (∃ who, (who = id ∨ who = payerToo) ∧ Same 4 A who) ∧ Paid P g (A 0) ∧ ∃ (first : Nat) (es : List Exit),
    ((∀ j, j < 4 → ∀ x, wd g (A 1 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y) →
      Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQBATCH", dgB (dgOf g (.ofNat (A 0 + aKey))), leB 8 (wAt g (.ofNat (D + Crossing.cSeq)))] (dgOf g (.ofNat (A 1 + aKey))) →
      IsBatch K P g (A 1) (dgOf g (.ofNat (A 0 + aKey))) (wAt g (.ofNat (D + Crossing.cSeq))) first es) ∧
    ∀ i to, to = dgOf g (.ofNat (A 2 + aKey)) ∨ to = whoever → ¬ Collides K (dgOf g (.ofNat (A 0 + aKey))) (wAt g (.ofNat (D + Crossing.cSeq))) es (sibsOf g D) i (claimExit g D to)
  escape : wd g tagAt = some (.ofNat Life.opEscape) → (∃ who, (who = id ∨ who = selfToo) ∧ Same 5 A who) ∧
    ∀ i, i = slotOf (dgAt4 g (.ofNat (D + 98))) → (∀ b ∈ openBlocks g (D + 2) i P.v.inbox, Q b.1 b.2) ∧
      (Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQESCAP", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 4 (.ofNat (i / 2048))] (dgOf g (.ofNat (A 2 + aKey))) →
        ((∀ j, j < 4 → ∀ x, wd g (A 2 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y) → Places Q P g (A 2) (i / 2048)) ∧
        ((∀ j, j < 4 → wd g (A 2 + (aOwner + 8 * j)) = some 0) → ∀ j, j < 2048 → ¬ paidAt Q P.v (i / 2048 * 2048 + j)))
  /-- The vault is one of entries alone, without key holders, and settles on a check that says what the batch paid. -/
  settle : wd g tagAt = some (.ofNat Settle.opSettle) → Same 8 A id ∧ g.load .b1 (.ofNat (A 1 + (aData + vEntries))) = some 1 ∧ dw g (A 1) vKeys = some 0 ∧
    (∀ x, dw g (A 1) vResolved = some x → x.toNat ≤ P.v.deposits.length) ∧ (Proof_ g A D l → ∃ es, Told K g (A 7) es) ∧
    ((∀ j, j < 4 → ∀ x, wd g (A 4 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y) → ∀ i, dw g (A 4) dIndex = some i →
      Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQDEPST", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 8 i] (dgOf g (.ofNat (A 4 + aKey))) →
      ∃ x, dw g (A 4) dSlot = some x ∧ P.sent[i.toNat]? = some x.toNat) ∧
    ∀ i : UInt64, (∃ x, wd g (A 3 + aLen) = some x ∧ depositLen ≤ x.toNat) →
      Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQDEPST", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 8 i] (dgOf g (.ofNat (A 3 + aKey))) →
      ∃ x, dw g (A 3) dSum = some x ∧ x.toNat = amt (P.v.deposits.take (i.toNat + 1))

variable {K : List UInt8 → Nat → UInt64}

theorem freeze_refines (T : Tidy' S) (asks : Asks) : Refines H Q N vault S asks Life.opFreeze 0 Life.freeze := fun B _ r _ _ _ now _ clk _ pos hV _ => by
  obtain ⟨-, t, told, acts, held, -, kept⟩ := Life.freeze_acts (H := H) (Q := Q) (N := N) (vault := vault) T B r hV
  obtain rfl := clk t told
  exact ⟨⟨_, _, .inr acts, pos, held⟩, kept⟩

theorem sends_some {P : Port} {back : Dg} {n now : Nat} (pos : Some_ P) (h : 0 < n) : Some_ (P.sends back n now) := fun e he => by
  rcases List.mem_append.1 he with he | he
  · exact pos e he
  · cases List.mem_singleton.1 he; exact h

/-- **Whatever is sent.** Who has an entry back is in its record, and the port does not ask who that is here. -/
theorem sending {op i : Nat} {s : Stm} {Ks : List Nat} {J : (Nat → Nat) → List Join} {k : Nat} (T : Tidy' S) (Y : SystemDoes S) (nd : Ks.Nodup) (hi : i ∈ Ks)
    (count : ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → ∀ i ∈ Ks, i < c)
    (e : sweepsOf Ks J s k (fun who o => isSent (who i + 1) o || untouches o.at_ (who i + 1)) = true) : Refines H Q N vault S (Fit Q S K) op i s := fun B _ r _ _ _ _ _ clk since pos hV f => by
  rcases sends_port (H := H) (Q := Q) (N := N) (vault := vault) T Y B nd (count B r) hi e r hV (reached_kept (port_reached since)) pos.1 f.time Dg.zero with ⟨n, now', told, -, acts, held, some_, kept⟩ | ⟨held, kept⟩
  · obtain rfl := clk _ told
    exact ⟨⟨_, _, .inr acts, ⟨some_, pos.2⟩, held⟩, kept⟩
  · exact ⟨⟨_, [], .inl rfl, pos, held⟩, kept⟩

theorem below {c m : Nat} {K : List Nat} (e : K.all (· < m) = true) (h : m ≤ c) : ∀ i ∈ K, i < c := fun i hi => Nat.lt_of_lt_of_le (of_decide_eq_true (List.all_eq_true.mp e i hi)) h

theorem post_refines (T : Tidy' S) (Y : SystemDoes S) : Refines H Q N vault S (Fit Q S K) Life.opPost 1 Life.post :=
  sending T Y (by decide) (by decide) (fun B r => below (m := 4) (by decide) (four_first B rfl r)) post_runs

theorem seal_refines (T : Tidy' S) (Y : SystemDoes S) : Refines H Q N vault S (Fit Q S K) SealedQueue.opSeal 1 SealedQueue.post :=
  sending T Y (by decide) (by decide) (fun B r => below (m := 4) (by decide) (four_first B rfl r)) seal_runs

theorem crossing_take_refines (T : Tidy' S) (Y : SystemDoes S) : Refines H Q N vault S (Fit Q S K) Crossing.opTake 4 Crossing.take :=
  sending T Y (by decide) (by decide) (fun B r => below (m := 7) (by decide) (Nat.le_of_eq (count_is (by decide +kernel) B r).symm)) crossing_take_runs

theorem crossing_seal_refines (T : Tidy' S) (Y : SystemDoes S) : Refines H Q N vault S (Fit Q S K) Crossing.opSeal 3 Crossing.seal_ :=
  sending T Y (by decide) (by decide) (fun B r => below (m := 6) (by decide) (Nat.le_of_eq (count_is (by decide +kernel) B r).symm)) crossing_seal_runs

/-- Its notes come before the count. -/
theorem count_five {S : Runtime} (T : Tidy' S) {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (r : Crossing.reclaim.eval S statements (n + 1) 1 g = .ok g') : c = 5 := by
  obtain ⟨m, h1, r⟩ := Res.bind_ok r
  obtain ⟨u, h2, -⟩ := Res.bind_ok r
  have h : (Crossing.note Crossing.reclaimNotes ++ Crossing.reclaimTests).eval S statements (n + 1) 1 g = .ok u := by
    show Res.bind (Stm.evalWith S statements (Stm.eval S statements n) 1 (Crossing.note Crossing.reclaimNotes) g) _ = _
    rw [h1]; exact h2
  exact counted (r := 320) (N := 5) T.tidy (by decide +kernel) B h (by decide) (by decide +kernel)

theorem resolve_refines (T : Tidy' S) (Y : SystemDoes S) (asks : Asks) : Refines H Q N vault S asks SealedQueue.opResolve 0 SealedQueue.resolve := fun B _ r _ _ _ _ _ _ _ pos hV _ =>
  have h := resolve_leaves T Y B r hV
  ⟨⟨_, [], .inl rfl, pos, h.1⟩, h.2⟩

theorem crossing_reclaim_refines (T : Tidy' S) (Y : SystemDoes S) : Refines H Q N vault S (Fit Q S K) Crossing.opReclaim 0 Crossing.reclaim := fun B t r _ _ _ now _ _ since pos hV f => by
  obtain ⟨hrec, there⟩ := f.crossed t
  obtain ⟨i, to, m, acts, held, kept, -⟩ := crossing_reclaim_acts (H := H) (Q := Q) (N := N) (vault := vault) (now := now) T Y B r (count_five T B r) hV (reached_kept (port_reached since)) hrec there
  exact ⟨⟨_, _, .inr acts, pos, held⟩, kept⟩

/-- A landing asks for eight accounts, after its notes. -/
theorem land_count (T : Tidy' S) {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (r : Crossing.land.eval S statements (n + 1) 1 g = .ok g') : 6 ≤ c := by
  obtain ⟨m, h1, r⟩ := Res.bind_ok r
  obtain ⟨u, h2, -⟩ := Res.bind_ok r
  obtain ⟨v, h3, -⟩ := Res.bind_ok h2
  obtain ⟨x, y, e1, e2, ge⟩ := Test.held (must_ok (n := n) (d := 1) h3).1
  have K := foot_keeps T.tidy (n + 1) 1 (Crossing.note Crossing.landNotes) (Crossing.landNotes.map fun x => (x.1, 8)) (by decide +kernel) g m B.flat h1
  have few := B.walked.few
  rw [show (Test.mk .ge (at_ countAt) 8).a = at_ countAt from rfl, at_val, K.wd B.flat (by decide) (by decide), B.walked.count] at e1
  cases e1; cases e2
  have ge : (8 : UInt64) ≤ .ofNat c := by simpa [evalJcc64] using ge
  rw [UInt64.le_iff_toNat_le, lit_toNat (by omega)] at ge
  have : (8 : UInt64).toNat = 8 := rfl
  omega

theorem land_refines (T : Tidy' S) (Y : SystemDoes S) (hK : Hashes S K) : Refines H Q N vault S (Fit Q S K) Crossing.opLand 1 Crossing.land := fun B t r _ _ _ now _ _ since pos hV f => by
  have c6 := land_count T B r
  obtain ⟨Wh, ⟨who, hw, q⟩, paid, first, es, hrec, apart⟩ := f.land t c6
  obtain ⟨i, to, whom, bad | ⟨m, -, -, acts, held, -, kept⟩⟩ := land_acts (H := H) (Q := Q) (N := N) (vault := vault) (now := now) T Y hK B Wh r c6 hw q hV paid (reached_kept (port_reached since)) hrec
  · exact absurd bad (apart i to whom)
  · exact ⟨⟨_, _, .inr acts, pos, held⟩, kept⟩

theorem hand_off_refines (T : Tidy' S) (Y : SystemDoes S) (asks : Asks) : Refines H Q N vault S asks Life.opHandOff 0 Life.handOff := fun B _ r _ _ _ _ _ _ _ pos hV _ =>
  have h := hand_off_leaves T Y B r hV
  ⟨⟨_, [], .inl rfl, pos, h.1⟩, h.2⟩

theorem flows_refines (T : Tidy' S) (Y : SystemDoes S) (asks : Asks) : Refines H Q N vault S asks Settle.opFlows 1 Settle.flows := fun B _ r _ _ _ _ _ _ _ pos hV _ =>
  have h := flows_leaves T Y B r hV
  ⟨⟨_, [], .inl rfl, pos, h.1⟩, h.2⟩

theorem check_settle_refines (T : Tidy' S) (Y : SystemDoes S) (asks : Asks) : Refines H Q N vault S asks Settle.opCheckSettle 1 Settle.checkSettle := fun B _ r _ _ _ _ _ _ _ pos hV _ =>
  have h := check_settle_leaves T Y B r hV
  ⟨⟨_, [], .inl rfl, pos, h.1⟩, h.2⟩

theorem expire_refines (T : Tidy' S) (Y : SystemDoes S) (asks : Asks) : Refines H Q N vault S asks OrderFill.opExpire 1 OrderFill.expire := fun B _ r _ _ _ _ _ _ _ pos hV _ =>
  have h := expire_leaves T Y B r hV
  ⟨⟨_, [], .inl rfl, pos, h.1⟩, h.2⟩

open Life Settle in
/-- It has a vault and changes nothing of it. -/
theorem deposit_close_refines (T : Tidy' S) : Refines H Q N vault S (Fit Q S K) Life.opDepositClose 0 Life.depositClose := fun B t r _ _ _ _ _ _ _ pos hV f => by
  obtain ⟨-, held, kept⟩ := Life.deposit_close T B r (f.close t) hV
  exact ⟨⟨_, [], .inl rfl, pos, held⟩, kept⟩

open Life Settle in
theorem deposit_refines (T : Tidy' S) (Y : SystemDoes S) : Refines H Q N vault S (Fit Q S K) Life.opDeposit 1 Life.deposit := fun B t r _ _ _ _ _ clk since pos hV f => by
  obtain ⟨W, four⟩ := f.deposit t
  obtain ⟨-, -, back, m, now', sent, -, -, -, kept⟩ := deposit_acts (H := H) (Q := Q) (N := N) (vault := vault) T Y B W r four hV (reached_kept (port_reached since)) pos.1 f.time
  obtain rfl := clk _ sent.clock
  exact ⟨⟨_, _, .inr sent.acts, ⟨sends_some pos.1 sent.some_, pos.2⟩, sent.held⟩, kept⟩

open Life Settle in
theorem fill_refines (T : Tidy' S) (Y : SystemDoes S) (hK : Hashes S K) : Refines H Q N vault S (Fit Q S K) OrderFill.opFill 1 OrderFill.fill := fun B t r _ _ _ _ _ clk since pos hV f => by
  obtain ⟨W, five⟩ := f.fill t
  obtain ⟨-, back, m, now', k, t', here, sent, -, -, -, -, -, -, -, -, -, kept, -⟩ :=
    fill_orders (H := H) (Q := Q) (N := N) (vault := vault) T Y hK B W r five hV (reached_kept (port_reached since)) pos.1 f.time
  obtain rfl := clk _ sent.clock
  exact ⟨⟨_, _, .inr sent.acts, ⟨sends_some pos.1 sent.some_, pos.2⟩, sent.held⟩, kept⟩

open Life Settle in
theorem reclaim_refines (T : Tidy' S) : Refines H Q N vault S (Fit Q S K) Life.opReclaim 0 Life.reclaim := fun B t r _ _ _ now _ _ since pos hV f => by
  obtain ⟨⟨who, hw, q⟩, hrec, there, key, pay⟩ := f.reclaim t
  obtain ⟨-, i, to, m, acts, held, -, y, y', -, -, -, kept⟩ :=
    Life.reclaim_acts (H := H) (Q := Q) (N := N) (vault := vault) (now := now) T B r hw q hV (reached_kept (port_reached since)) hrec there key pay
  exact ⟨⟨_, _, .inr acts, pos, held⟩, kept⟩

open Life Settle in
theorem claim_refines (T : Tidy' S) (hK : Hashes S K) : Refines H Q N vault S (Fit Q S K) Life.opClaim 0 Life.claim := fun B t r _ _ _ now _ _ since pos hV f => by
  obtain ⟨⟨who, hw, q⟩, paid, first, es, hrec, apart⟩ := f.claim t
  obtain ⟨-, i, to, -, whom, bad | ⟨m, -, -, acts, held, -, -, kept, -⟩⟩ :=
    claim_acts (H := H) (Q := Q) (N := N) (vault := vault) (now := now) T hK B r hw q hV paid (reached_kept (port_reached since)) hrec
  · exact absurd bad (apart i to (whom.imp id (·.1)))
  · exact ⟨⟨_, _, .inr acts, pos, held⟩, kept⟩

open Life Settle in
/-- The ledger's own hash is the one that its program computes. -/
theorem escape_refines (T : Tidy' S) (Y : SystemDoes S) (nb : ¬ Broken PanZk.Zkvm.HiddenSponge.turbo Q) : Refines PanZk.Zkvm.HiddenSponge.turbo Q N vault S (Fit Q S K) Life.opEscape 1 Life.escape := fun B t r _ _ _ now _ _ since pos hV f => by
  obtain ⟨⟨who, hw, q⟩, rest⟩ := f.escape t
  obtain ⟨asked, hrec⟩ := rest _ rfl
  obtain ⟨-, n, -, acts, held, -, kept, -⟩ := escape_acts (Q := Q) (N := N) (vault := vault) (now := now) T Y B r hw q hV (reached_kept (port_reached since)) rfl asked hrec nb
  refine ⟨⟨_, _, .inr acts, ⟨pos.1, fun e he => ?_⟩, held⟩, kept⟩
  obtain ⟨p, hp, ep, there⟩ := pos.2 e he
  exact ⟨p, hp, ep, List.mem_cons_of_mem _ there⟩

open Life Settle in
theorem settle_refines (T : Tidy' S) (Y : SystemDoes S) (hK : Hashes S K) : Refines H Q N vault S (Fit Q S K) Settle.opSettle 1 Settle.settle := fun B t r _ _ _ _ _ clk since pos hV f => by
  obtain ⟨q, ent, keys, res, chk, next, last⟩ := f.settle t
  obtain ⟨-, now', inbox, more, es, told, -, ⟨x, hx, e⟩, kept, acts, held, -⟩ :=
    settle_acts (H := H) (Q := Q) (N := N) (vault_ := vault) T Y hK B r q hV (reached_kept (port_reached since)) (since_timed since).all ent res chk next last
  obtain rfl := clk _ told
  rw [keys] at hx; cases hx
  subst e
  exact ⟨⟨_, _, .inr acts, pos, held⟩, kept⟩

/-- An account's way home asks for seven accounts before anything else. -/
theorem home_count {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (r : Crossing.escape.eval S statements (n + 1) 1 g = .ok g') : 7 ≤ c := by
  obtain ⟨m, h, -⟩ := Res.bind_ok r
  obtain ⟨x, y, e1, e2, ge⟩ := Test.held (must_ok h).1
  have few := B.walked.few
  have e1 : (at_ countAt).val g = some x := e1
  rw [at_val, B.walked.count] at e1
  cases e1; cases e2
  have ge : (7 : UInt64) ≤ .ofNat c := by simpa [evalJcc64] using ge
  rw [UInt64.le_iff_toNat_le, lit_toNat (by omega)] at ge
  exact ge

/-- **An account that crossed comes home**, with all it has in the vault's ledger and in the instances below it. -/
theorem home_refines (T : Tidy' S) (Y : SystemDoes S) (nb : ¬ Broken PanZk.Zkvm.HiddenSponge.turbo Q) : Refines PanZk.Zkvm.HiddenSponge.turbo Q N vault S (Fit Q S K) Crossing.opEscape 1 Crossing.escape := fun B t r _ _ _ now _ _ since pos hV f => by
  have c7 := home_count B r
  obtain ⟨x, ds, sh, acts, held, kept, sho⟩ := Crossing.home_acts (Q := Q) (N := N) (vault := vault) (now := now) T Y B r c7 hV (reached_kept (port_reached since)) (f.home t c7) pos.2 nb
  exact ⟨⟨_, _, .inr acts, ⟨pos.1, sho⟩, held⟩, kept⟩

/-- The instructions whose `Refines` is a theorem of this file. One that is added leaves `owed`. -/
def shown : List Nat := [Life.opDeposit, Settle.opSettle, Life.opClaim, Life.opFreeze, Life.opReclaim, Life.opEscape, Life.opDepositClose, OrderFill.opFill, Life.opHandOff, Settle.opFlows, Settle.opCheckSettle, OrderFill.opExpire, Life.opPost, SealedQueue.opSeal, Crossing.opTake, Crossing.opSeal, SealedQueue.opResolve, Crossing.opReclaim, Crossing.opLand, Crossing.opEscape]
/-- What is still a premise of `whatever_anybody_sends`, and all of it: nothing. -/
def owed : List Nat := (onVault.map (·.1)).filter fun op => !shown.contains op
theorem nothing_is_owed : owed = [] := by decide

/-- One instruction has its vault in one place. -/
theorem one_vault : ∀ x ∈ onVault, ∀ y ∈ onVault, x.1 = y.1 → x.2 = y.2 := by decide

/-- **Every instruction of the program that has a vault is the model's**, by the ledger's own hash. One that is added to the table and has no proof fails here. -/
theorem every_instruction (T : Tidy' S) (Y : SystemDoes S) (hK : Hashes S K) (nb : ¬ Broken PanZk.Zkvm.HiddenSponge.turbo Q) : ∀ op i s, (op, i) ∈ onVault → (op, s) ∈ handlers → Refines PanZk.Zkvm.HiddenSponge.turbo Q N vault S (Fit Q S K) op i s := by
  intro op i s hi hs
  have at_ : ∀ {k : Nat}, (op, k) ∈ onVault → i = k := fun h => one_vault _ hi _ h rfl
  simp only [handlers, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exfalso; exact ((by decide : ∀ x ∈ onVault, x.1 ≠ Life.opOpen) _ hi rfl)
  · obtain rfl := at_ (k := 1) (by decide); unfold Refines; intro _ _ _ _ _ _ _ _ _ B t r _ _ _ _ a b c d e f; exact deposit_refines T Y B t r a b c d e f
  · obtain rfl := at_ (k := 1) (by decide); unfold Refines; intro _ _ _ _ _ _ _ _ _ B t r _ _ _ _ a b c d e f; exact settle_refines T Y hK B t r a b c d e f
  · obtain rfl := at_ (k := 0) (by decide); unfold Refines; intro _ _ _ _ _ _ _ _ _ B t r _ _ _ _ a b c d e f; exact claim_refines T hK B t r a b c d e f
  · obtain rfl := at_ (k := 0) (by decide); unfold Refines; intro _ _ _ _ _ _ _ _ _ B t r _ _ _ _ a b c d e f; exact hand_off_refines T Y _ B t r a b c d e f
  · exfalso; exact ((by decide : ∀ x ∈ onVault, x.1 ≠ Settle.opCheckClose) _ hi rfl)
  · obtain rfl := at_ (k := 1) (by decide); unfold Refines; intro _ _ _ _ _ _ _ _ _ B t r _ _ _ _ a b c d e f; exact flows_refines T Y _ B t r a b c d e f
  · obtain rfl := at_ (k := 1) (by decide); unfold Refines; intro _ _ _ _ _ _ _ _ _ B t r _ _ _ _ a b c d e f; exact check_settle_refines T Y _ B t r a b c d e f
  · obtain rfl := at_ (k := 0) (by decide); unfold Refines; intro _ _ _ _ _ _ _ _ _ B t r _ _ _ _ a b c d e f; exact freeze_refines T _ B t r a b c d e f
  · obtain rfl := at_ (k := 0) (by decide); unfold Refines; intro _ _ _ _ _ _ _ _ _ B t r _ _ _ _ a b c d e f; exact reclaim_refines T B t r a b c d e f
  · obtain rfl := at_ (k := 1) (by decide); unfold Refines; intro _ _ _ _ _ _ _ _ _ B t r _ _ _ _ a b c d e f; exact escape_refines T Y nb B t r a b c d e f
  · obtain rfl := at_ (k := 0) (by decide); unfold Refines; intro _ _ _ _ _ _ _ _ _ B t r _ _ _ _ a b c d e f; exact deposit_close_refines T B t r a b c d e f
  · obtain rfl := at_ (k := 1) (by decide); unfold Refines; intro _ _ _ _ _ _ _ _ _ B t r _ _ _ _ a b c d e f; exact post_refines T Y B t r a b c d e f
  · exfalso; exact ((by decide : ∀ x ∈ onVault, x.1 ≠ Settle.opTakeCheck) _ hi rfl)
  · obtain rfl := at_ (k := 1) (by decide); unfold Refines; intro _ _ _ _ _ _ _ _ _ B t r _ _ _ _ a b c d e f; exact fill_refines T Y hK B t r a b c d e f
  · obtain rfl := at_ (k := 1) (by decide); unfold Refines; intro _ _ _ _ _ _ _ _ _ B t r _ _ _ _ a b c d e f; exact expire_refines T Y _ B t r a b c d e f
  · obtain rfl := at_ (k := 1) (by decide); unfold Refines; intro _ _ _ _ _ _ _ _ _ B t r _ _ _ _ a b c d e f; exact seal_refines T Y B t r a b c d e f
  · obtain rfl := at_ (k := 0) (by decide); unfold Refines; intro _ _ _ _ _ _ _ _ _ B t r _ _ _ _ a b c d e f; exact resolve_refines T Y _ B t r a b c d e f
  · obtain rfl := at_ (k := 4) (by decide); unfold Refines; intro _ _ _ _ _ _ _ _ _ B t r _ _ _ _ a b c d e f; exact crossing_take_refines T Y B t r a b c d e f
  · obtain rfl := at_ (k := 3) (by decide); unfold Refines; intro _ _ _ _ _ _ _ _ _ B t r _ _ _ _ a b c d e f; exact crossing_seal_refines T Y B t r a b c d e f
  · obtain rfl := at_ (k := 1) (by decide); unfold Refines; intro _ _ _ _ _ _ _ _ _ B t r _ _ _ _ a b c d e f; exact land_refines T Y hK B t r a b c d e f
  · exfalso; exact ((by decide : ∀ x ∈ onVault, x.1 ≠ Crossing.opBack) _ hi rfl)
  · obtain rfl := at_ (k := 1) (by decide); unfold Refines; intro _ _ _ _ _ _ _ _ _ B t r _ _ _ _ a b c d e f; exact home_refines T Y nb B t r a b c d e f
  · obtain rfl := at_ (k := 0) (by decide); unfold Refines; intro _ _ _ _ _ _ _ _ _ B t r _ _ _ _ a b c d e f; exact crossing_reclaim_refines T Y B t r a b c d e f

/-! ## A life -/

/-- What `Held` reads of an account: its fields, and its lamports. -/
theorem Held.elsewhere {P : Port} {rent more : Nat} {g g₂ : GuestMem} {a a₂ : Nat} (h : Held P rent g a)
    (data : ∀ w o, aData ≤ o → o + size w ≤ aData + vaultLen → g₂.load w (.ofNat (a₂ + o)) = g.load w (.ofNat (a + o))) (lam : ∀ x, wd g (a + aLamports) = some x → ∃ y, wd g₂ (a₂ + aLamports) = some y ∧ y.toNat = x.toNat + more) :
    Held P (rent + more) g₂ a₂ := by
  have same : ∀ o, o + 8 ≤ vaultLen → dw g₂ a₂ o = dw g a o := fun o h => data .b8 (aData + o) (Nat.le_add_right _ _) (by simp only [size]; omega)
  obtain ⟨x, h1, h2⟩ := h.lamports
  obtain ⟨y, h3, h4⟩ := lam x h1
  exact { frozen := (data .b1 _ (Nat.le_add_right _ _) (by decide)).trans h.frozen
          made := by rw [same _ (by decide)]; exact h.made
          sum := by rw [same _ (by decide)]; exact h.sum
          inbox := by rw [same _ (by decide)]; exact h.inbox
          taken := by rw [same _ (by decide)]; exact h.taken
          exited := by rw [same _ (by decide)]; exact h.exited
          reclaimed := by rw [same _ (by decide)]; exact h.reclaimed
          escaped := by rw [same _ (by decide)]; exact h.escaped
          settled := by rw [same _ (by decide)]; exact h.settled
          lease := by rw [same _ (by decide)]; exact h.lease
          wind := by rw [same _ (by decide)]; exact h.wind
          window := by rw [same _ (by decide)]; exact h.window
          gap := by rw [same _ (by decide)]; exact h.gap
          next := by rw [same _ (by decide)]; exact h.next
          root := by obtain ⟨x, r, e⟩ := h.root; exact ⟨x, fun i hi => (same _ ((by decide : ∀ i, i < 4 → vState + 8 * i + 8 ≤ vaultLen) i hi)).trans (r i hi), e⟩
          lamports := ⟨y, h3, by omega⟩ }

variable (H Q N vault S)

/-- **The life of a vault's account**: in the memory `g`, at the address `a`, with the slot of the last instruction. Each run of the file is on a memory of its own, in which the runtime lays the account out as
the one before left it. -/
inductive Lives (asks : Asks) (out : Assembled) (h : SyscallHandler) : Nat → GuestMem → Nat → Prop where
  /-- `OPEN` made it: a port with nothing in it. -/
  | opened {g : GuestMem} {a rent : Nat} (root : Dg) (now lease wind window gap : Nat) (is : Held ⟨⟨[], 0, [], root, now, lease, wind, false, [], [], [], [], 0, []⟩, [], window, gap⟩ rent g a) :
      Lives asks out h now g a
  /-- A transaction ran the file, with success. The instruction that it was has a vault, at `a'`: there the runtime laid the account out as it was, and the others are what the instruction asks. -/
  | ran {clock now k : Nat} {g : GuestMem} {vm v : VmState} {a a' : Nat} (was : Lives asks out h clock g a) (on : clock ≤ now) (clk : Tells S now)
      (V : Entry vm) (F : Flat vm.mem) (run : runFuel out.prog h k vm = .halt .ok v)
      (accounts_ : ∀ {m : GuestMem} {c D l op : Nat} {A L : Nat → Nat}, Began vm.mem m c A L D l → (at_ tagAt).val m = some (.ofNat op) → ∃ i, (op, i) ∈ onVault ∧ A i = a' ∧
        ∀ {P : Port} {rent : Nat}, Held P rent g a → Held P rent m a' ∧ asks P m c A D l) : Lives asks out h now v.mem a'
  /-- Anything else that happened on Solana: the account's data, which is as long as it was, is what it was, and it has no less. -/
  | other {clock now more : Nat} {g g₂ : GuestMem} {a a₂ : Nat} (was : Lives asks out h clock g a) (on : clock ≤ now)
      (data : ∀ w o, aData ≤ o → o + size w ≤ aData + vaultLen → g₂.load w (.ofNat (a₂ + o)) = g.load w (.ofNat (a + o)))
      (lam : ∀ x, wd g (a + aLamports) = some x → ∃ y, wd g₂ (a₂ + aLamports) = some y ∧ y.toNat = x.toNat + more) : Lives asks out h now g₂ a₂

variable {H Q N vault S}

/-- **Whatever anybody sends, the vault is the model's.** At each moment of its life the account is a port that some instructions of the model led to, one after another in the slots that the runtime
told, the last of them no later than this. -/
theorem whatever_anybody_sends {asks : Asks} (all : ∀ op i s, (op, i) ∈ onVault → (op, s) ∈ handlers → Refines H Q N vault S asks op i s) {out : Assembled} (b : build = .ok out) {h : SyscallHandler}
    (hS : Answers h S) {clock : Nat} {g : GuestMem} {a : Nat} (life : Lives S asks out h clock g a) :
    ∃ P rent slot, slot ≤ clock ∧ Since H Q N vault slot P ∧ Mine P ∧ Held P rent g a := by
  induction life with
  | opened root now lease wind window gap is => exact ⟨_, _, now, Nat.le_refl _, .opened root now lease wind window gap, ⟨(fun _ h => by cases h), fun _ h => by cases h⟩, is⟩
  | @ran clock now k g vm v a a' _ on clk V F run accounts_ ih =>
    obtain ⟨P, rent, slot, le, since, pos, held⟩ := ih
    obtain ⟨m, c, A, L, D, l, B, op, -, tag, r⟩ := any_run_is_the_models all b hS V F run
    obtain ⟨i, is, rfl, laid⟩ := accounts_ B tag
    obtain ⟨held, met⟩ := laid held
    obtain ⟨P', ps, step, pos', held'⟩ := r i is (Nat.le_trans le on) clk since pos held met
    rcases step with rfl | act
    · exact ⟨P', _, slot, Nat.le_trans le on, since, pos, held'⟩
    · exact ⟨P', _, now, Nat.le_refl _, .then_ now (Nat.le_trans le on) since act, pos', held'⟩
  | @other clock now more g g₂ a a₂ _ on data lam ih =>
    obtain ⟨P, rent, slot, le, since, pos, held⟩ := ih
    exact ⟨P, rent + more, slot, Nat.le_trans le on, since, pos, held.elsewhere data lam⟩

/-- **The vault is the model's**, whoever sends it what, with no premise about any handler; or two different things that the ledger hashed have one digest (`Broken`). What is left to take for granted is `Fit`, of the other accounts that an instruction is given, what the runtime
does (`Tidy'`, `SystemDoes`, `Hashes`, `Answers`), and in `Lives.other` that nobody but its program writes an account. -/
theorem the_vault_is_the_models (T : Tidy' S) (Y : SystemDoes S) (hK : Hashes S K) {out : Assembled} (b : build = .ok out) {h : SyscallHandler} (hS : Answers h S) {clock : Nat} {g : GuestMem} {a : Nat}
    (life : Lives S (Fit Q S K) out h clock g a) :
    Broken PanZk.Zkvm.HiddenSponge.turbo Q ∨ ∃ P rent slot, slot ≤ clock ∧ Since PanZk.Zkvm.HiddenSponge.turbo Q N vault slot P ∧ Mine P ∧ Held P rent g a := by
  by_cases nb : Broken PanZk.Zkvm.HiddenSponge.turbo Q
  · exact .inl nb
  · exact .inr (whatever_anybody_sends (every_instruction T Y hK nb) b hS life)

/-- So it can pay whom it owes, pays nobody twice, and an entry is taken or returned by a slot that its sender can compute (`taken_or_returned`). -/
theorem and_so_it_is_solvent {asks : Asks} (all : ∀ op i s, (op, i) ∈ onVault → (op, s) ∈ handlers → Refines H Q N vault S asks op i s) {out : Assembled} (b : build = .ok out) {h : SyscallHandler}
    (hS : Answers h S) {clock : Nat} {g : GuestMem} {a : Nat} (life : Lives S asks out h clock g a) : ∃ P rent, Held P rent g a ∧
      P.v.lamports = still P.v.untaken P.v.inbox P.v.reclaimed + still P.v.exits 0 P.v.claimed + (P.v.taken - amt P.v.exits - P.v.left) ∧ P.v.claimed.Nodup ∧ P.v.reclaimed.Nodup := by
  obtain ⟨P, rent, _, _, since, _, held⟩ := whatever_anybody_sends all b hS life
  exact ⟨P, rent, held, (port_solvent since).1, (port_once since).1, (port_once since).2.1⟩

#assert_std_axioms freeze_refines deposit_close_refines deposit_refines fill_refines reclaim_refines claim_refines escape_refines settle_refines hand_off_refines flows_refines check_settle_refines expire_refines post_refines seal_refines crossing_take_refines crossing_seal_refines resolve_refines crossing_reclaim_refines land_refines home_refines every_instruction the_vault_is_the_models the_table_is_whole any_run_is_the_models whatever_anybody_sends and_so_it_is_solvent

end
end SolanaLift.Vault
