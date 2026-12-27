-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.AccountScanCalls
import SolanaLift.Vault.AccountScanRuntime
import SolanaLift.Vault.CleanKept
import SolanaLift.Vault.CleanLedgerRuns

/-!
# The stake program leaves the accounts of other programs alone

`main_dispatched`: a run of `stake.so` that goes through is one of its four instructions, over the accounts that the walk found. `stake_program_touches_zero_vault_accounts`: take any account that the instruction was given, in
whatever place and however often, whose owner is neither the stake program, nor the System program, nor a token program. Its header and all its data are after the instruction what they were, byte for byte. There is one place
where such an account can be paid: who signs a withdrawal has the rent of the staker's record when that is closed, and may be any program's account that signs. That moves no byte but the lamports, which rise.

A vault of `vault_node.so` is such an account (`stake_leaves_vaults`), and so are its inbox records and outboxes.
-/

namespace SolanaLift.Vault.Stake
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit Clean AccountScan

set_option autoImplicit false
set_option maxRecDepth 8000

variable {S : Runtime} {g₀ g g' m : GuestMem} {k op c D l i : Nat} {A L : Nat → Nat}

/-! ## Which instruction ran -/

theorem handler_location (j : Nat) (x : Nat × Stm) (hx : handlers[j]? = some x) : statements[fStakeHandlers + (0 + j)]? = some x.2 := by
  unfold statements
  rw [List.getElem?_append_right (by change 5 ≤ 5 + (0 + j); omega), List.getElem?_map,
    show fStakeHandlers + (0 + j) - [main, roundF, permuteF fRound, absorbF fPermute, createF].length = j from by change 5 + (0 + j) - 5 = j; omega, hx]
  rfl

/-- The instruction, by the evaluation of its body at depth one. -/
inductive Dispatched (S : Runtime) (g m : GuestMem) : Nat → Prop where
  | bond {n : Nat} (r : Stake.bond.eval S statements (n + 1) 1 g = .ok m) : Dispatched S g m opBond
  | unbond {n : Nat} (r : Stake.unbond.eval S statements (n + 1) 1 g = .ok m) : Dispatched S g m opUnbond
  | withdrawStake {n : Nat} (r : Stake.withdrawStake.eval S statements (n + 1) 1 g = .ok m) : Dispatched S g m opWithdrawStake
  | slashEquivocation {n : Nat} (r : Stake.slashEquivocation.eval S statements (n + 1) 1 g = .ok m) : Dispatched S g m opSlashEquivocation

theorem main_dispatched (F : Flat g₀) (e : main.eval S statements k 0 g₀ = .ok g') :
    ∃ g c A L D l op m, Began g₀ g c A L D l ∧ wd g tagAt = some (.ofNat op) ∧ Dispatched S g m op ∧ (wd m tagAt = some (.ofNat op) → g' = m) := by
  cases k with
  | zero => cases e
  | succ n =>
    have r : (mainOf handlers fStakeHandlers).eval S statements (n + 1) 0 g₀ = .ok g' := e
    have small : ∀ x ∈ handlers, x.1 < 256 := fun x hx => of_decide_eq_true (List.all_eq_true.mp (show handlers.all (fun x => decide (x.1 < 256)) = true by decide +kernel) x hx)
    obtain ⟨m0, m1, tag, F1, h0, byte, K1, t, x, hx, rfl, m, r, fin⟩ := table_runs handler_location stake_opcodes_nodup small F r
    cases n with
    | zero => cases r
    | succ n =>
      obtain ⟨c, A, L, D, l, K0, w⟩ := walked F h0
      have t0 : tagAt = heap + 1176 := rfl
      refine ⟨m1, c, A, L, D, l, x.1, m, ⟨F1, w.keeps K0.flat K1 ?_, K0.trans (K1.widen ?_)⟩, by rw [← at_val]; exact t, ?_, fun e => fin (by rw [at_val]; exact e)⟩
      · intro x hx; cases List.mem_singleton.1 hx; simp only [t0, heap, input]; omega
      · intro x hx; cases List.mem_singleton.1 hx
        exact ⟨_, List.mem_singleton_self _, by simp only [t0]; omega⟩
      · simp only [handlers, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact .bond r
        · exact .unbond r
        · exact .withdrawStake r
        · exact .slashEquivocation r

/-- How many accounts each instruction takes. -/
def accountCounts (op : Nat) : List Nat := if op = opBond then [9, 10, 11] else if op = opUnbond then [3] else [7]

theorem Dispatched.counts (h : Dispatched S g m op) (B : Began g₀ g c A L D l) : c ∈ accountCounts op := by
  have few := B.walked.few
  have at_c : ∀ {x : UInt64}, (at_ countAt).val g = some x → x.toNat = c := fun h => by
    rw [at_val, B.walked.count] at h; cases h; exact lit_toNat (by omega)
  have one : ∀ {err N n : Nat} {b : Stm} {k : List Stm}, N < 2 ^ 64 → (Stm.all (must err (eq (at_ countAt) (lit N)) :: b :: k)).eval S statements (n + 1) 1 g = .ok m → c = N := fun hN r => by
    obtain ⟨_, a, -⟩ := all_ok r
    obtain ⟨x, h1, h2⟩ := eq_held (must_ok a).1
    cases h2
    rw [← at_c h1, lit_toNat hN]
  cases h with
  | bond r =>
    obtain ⟨m1, h1, r1⟩ := all_ok r
    obtain ⟨t1, e⟩ := must_ok h1
    rw [e] at r1
    obtain ⟨m2, h2, -⟩ := all_ok r1
    obtain ⟨t2, -⟩ := must_ok h2
    obtain ⟨a, b, ha, hb, le1⟩ := le_held t1
    obtain ⟨a', b', ha', hb', le2⟩ := le_held t2
    cases ha; cases hb'
    rw [at_c hb] at le1
    rw [at_c ha'] at le2
    have le1 : 9 ≤ c := le1
    have le2 : c ≤ 11 := le2
    have : c = 9 ∨ c = 10 ∨ c = 11 := by omega
    simpa [accountCounts] using this
  | unbond r => have := one (N := 3) (by decide) r; subst this; decide
  | withdrawStake r => have := one (N := 7) (by decide) r; subst this; decide
  | slashEquivocation r => have := one (N := 7) (by decide) r; subst this; decide

/-! ## An account of another program -/

/-- The account at `a` has an owner that is not the program whose address is at `pid`, nor the System program, nor one of the two token programs. -/
structure Foreign (g : GuestMem) (pid a : Nat) : Prop where
  program : ¬ ∀ j, j < 4 → ∃ x, wd g (a + (aOwner + 8 * j)) = some x ∧ wd g (pid + 8 * j) = some x
  known : ∀ key ∈ [0, 0, 0, 0] :: Crossing.tokenKeys, ¬ ∀ j, j < 4 → wd g (a + (aOwner + 8 * j)) = some (key.getD j 0)

/-- `n` bytes from `p` on are the same. -/
def SameBytes (g m : GuestMem) (p n : Nat) : Prop := ∀ x : UInt64, p ≤ x.toNat → x.toNat < p + n → (memOf m).byte x = (memOf g).byte x

/-- All of the account's header but its lamports, its data, and the room after them. -/
def BodySame (g m : GuestMem) (a len : Nat) : Prop := SameBytes g m a aLamports ∧ SameBytes g m (a + aLen) (8 + len + growth)

/-- Any account, watched whole but for the lamports, which the scan has for itself. -/
def foreign (c : Nat) (no : List Nat) : Asked where
  c := c
  self := none
  ours := false
  known := []
  fixed := [(0, some aLamports), (aLen, none)]
  amt := .ix 1
  no := no

def still (s : AccountScan.St) : Bool := decide (s.lam = .same)
def risen (s : AccountScan.St) : Bool := decide (s.lam = .same ∨ s.lam = .up)

theorem bond_scan : ([9, 10, 11].all fun c => ends (foreign c []) statements Stake.bond still) = true := by decide +kernel
theorem unbond_scan : ends (foreign 3 []) statements Stake.unbond still = true := by decide +kernel
theorem withdraw_scan : (ends (foreign 7 []) statements Stake.withdrawStake risen && ends (foreign 7 [0]) statements Stake.withdrawStake still) = true := by decide +kernel
theorem slash_scan : ends (foreign 7 []) statements Stake.slashEquivocation still = true := by decide +kernel

theorem left_alone (H : AccountScan.Calls S) (O : OwnersPay S) (B : Began g₀ g c A L D l) (r : Dispatched S g m op) (hi : i < c) (v : Foreign g (D + l) (A i)) :
    Flat m ∧ BodySame g m (A i) (L i) ∧ (wd m (A i + aLamports) = wd g (A i + aLamports) ∨ op = opWithdrawStake ∧ A i = A 0 ∧ num g (A i + aLamports) ≤ num m (A i + aLamports)) := by
  have hc := r.counts B
  let Γ : Ctx := ⟨S, g, c, A, L, D, l, i, (wd g (D + 1)).getD 0, g, True⟩
  have go : ∀ {body : Stm} {n : Nat}, body.eval S statements (n + 1) 1 g = .ok m → ∀ {no : List Nat} {ok : AccountScan.St → Bool}, ends (foreign c no) statements body ok = true → (∀ j ∈ no, j < c → A j ≠ A i) →
      ∃ s, ok s = true ∧ Inv (foreign c no) Γ s m := fun r _ _ h hn =>
    ends_ok (Γ := Γ) H (fun _ => O) h (fun sd =>
      { flat := B.flat, walk := B.walked, count := rfl, here := hi, self := fun _ q => (by cases q), no := fun _ => hn, ours := fun h => (by cases h), alien := fun _ _ => ⟨v.program, v.known⟩, known := fun _ h => (by cases h),
        held := fun _ h => (by cases h), amt := fun x h => (by have h : wd g (D + 1) = some x := h; show x = (wd g (D + 1)).getD 0; rw [h]; rfl), sound := sd }) r
  have low := B.walked.walk.low i hi
  have body : ∀ {no : List Nat} {s : AccountScan.St}, Inv (foreign c no) Γ s m → BodySame g m (A i) (L i) := fun I =>
    ⟨fun x h1 h2 => I.core.fixed trivial (0, some aLamports) List.mem_cons_self x ⟨_, List.mem_singleton_self _, h1, h2⟩,
      fun x h1 h2 => I.core.fixed trivial (aLen, none) (List.mem_cons_of_mem _ (List.mem_singleton_self _)) x ⟨_, List.mem_singleton_self _, h1, by
        have a4 := aLen_eq; have a5 := aData_eq
        show x.toNat < A i + aLen + (span (L i) - aLen)
        unfold span; omega⟩⟩
  -- A word that is the same number can be read before as it can after.
  have word : ∀ {no : List Nat} {s : AccountScan.St}, Inv (foreign c no) Γ s m → s.lam = .same → wd m (A i + aLamports) = wd g (A i + aLamports) := fun {no s} I e => by
    have h := (I.track trivial).lam
    rw [e] at h
    have h : num m (A i + aLamports) = num g (A i + aLamports) := h
    have rd := I.core.rd
    have some_ : ∀ {a b : GuestMem}, Flat a → Flat b → (memOf b).rd = (memOf a).rd → wd a (A i + aLamports) = none → wd b (A i + aLamports) = none := fun Fa Fb e h =>
      load_none Fb fun r => by
        have := load_word Fa (show Readable _ (.ofNat (A i + aLamports)) (size .b8) from by unfold Readable at r ⊢; rwa [← e])
        rw [show GuestMem.load _ .b8 (.ofNat (A i + aLamports)) = none from h] at this; cases this
    unfold num at h
    cases e1 : wd g (A i + aLamports) with
    | none => exact some_ B.flat I.core.flat rd e1
    | some x => cases e2 : wd m (A i + aLamports) with
      | none => rw [some_ I.core.flat B.flat rd.symm e2] at e1; cases e1
      | some y => rw [e1, e2] at h; exact congrArg some (UInt64.toNat_inj.mp h)
  cases r with
  | bond r =>
    obtain ⟨s, k, I⟩ := go r (List.all_eq_true.mp bond_scan c hc) (fun _ h => by cases h)
    exact ⟨I.core.flat, body I, .inl (word I (of_decide_eq_true k))⟩
  | unbond r =>
    cases List.mem_singleton.1 hc
    obtain ⟨s, k, I⟩ := go r unbond_scan (fun _ h => by cases h)
    exact ⟨I.core.flat, body I, .inl (word I (of_decide_eq_true k))⟩
  | slashEquivocation r =>
    cases List.mem_singleton.1 hc
    obtain ⟨s, k, I⟩ := go r slash_scan (fun _ h => by cases h)
    exact ⟨I.core.flat, body I, .inl (word I (of_decide_eq_true k))⟩
  | withdrawStake r =>
    cases List.mem_singleton.1 hc
    obtain ⟨b1, b2⟩ := Bool.and_eq_true_iff.1 withdraw_scan
    by_cases e : A i = A 0
    · obtain ⟨s, k, I⟩ := go r b1 (fun _ h => by cases h)
      refine ⟨I.core.flat, body I, ?_⟩
      rcases of_decide_eq_true k with k | k
      · exact .inl (word I k)
      · have h := (I.track trivial).lam
        rw [k] at h
        exact .inr ⟨rfl, e, h⟩
    · obtain ⟨s, k, I⟩ := go r b2 (fun j hj _ => by cases List.mem_singleton.1 hj; exact fun h => e h.symm)
      exact ⟨I.core.flat, body I, .inl (word I (of_decide_eq_true k))⟩

/-- **The stake program leaves every account of another program as it was.** For every place `i` in the accounts of an instruction, repeated accounts included: when the owner of the account there is neither the stake program nor the
System program nor a token program, all its bytes from the header on are the same, but for the lamports; and those are the same too, unless the instruction is a withdrawal, the account is the first, which signs it, and is paid
the rent of the record that is closed. -/
theorem stake_program_touches_zero_vault_accounts (H : AccountScan.Calls S) (O : OwnersPay S) (B : Began g₀ g c A L D l) (r : Dispatched S g m op) (hi : i < c) (v : Foreign g (D + l) (A i)) :
    BodySame g m (A i) (L i) ∧ (wd m (A i + aLamports) = wd g (A i + aLamports) ∨ op = opWithdrawStake ∧ A i = A 0 ∧ num g (A i + aLamports) ≤ num m (A i + aLamports)) := (left_alone H O B r hi v).2

/-- An account that the stake program leaves alone is not one that signs a withdrawal. The signer's flag is the second byte of its header. -/
theorem withdraw_signs (r : Dispatched S g m opWithdrawStake) (B : Began g₀ g c A L D l) : ∃ x, g.load .b1 (.ofNat (A 0 + aSigner)) = some x ∧ x ≠ 0 := by
  have hc := r.counts B
  cases List.mem_singleton.1 hc
  cases r with
  | withdrawStake r =>
    obtain ⟨m1, h1, r1⟩ := all_ok r
    rw [(must_ok h1).2] at r1
    obtain ⟨m2, h2, r2⟩ := all_ok r1
    rw [AccountScan.need_same h2] at r2
    obtain ⟨m3, h3, -⟩ := all_ok r2
    obtain ⟨x, y, hx, hy, ne⟩ := ne_held (must_ok h3).1
    cases hy
    have hx : ((acct 0).val g).bind (fun a => g.load .b1 (a + off (.ofNat aSigner))) = some x := hx
    rw [show (acct 0).val g = _ from (at_val ..).trans (B.walked.walk.table 0 (by decide)), Option.bind_some, ofNat_off _ (by decide)] at hx
    exact ⟨x, hx, ne⟩

/-- **A custody vault that the stake program is given is left byte for byte as it was**: `vault` is the address of the custody program's key, another than the stake program's and none of the System program's and the token programs'.
A vault signs for nothing but its program's own calls of a token program, so its signer's flag is not set. -/
theorem stake_leaves_vaults (H : AccountScan.Calls S) (O : OwnersPay S) (B : Began g₀ g c A L D l) (r : Dispatched S g m op) (hi : i < c) {vault : Nat} (v : Clean.IsVault g vault (A i))
    (ne : ¬ ∀ j, j < 4 → ∃ x, wd g (vault + 8 * j) = some x ∧ wd g (D + l + 8 * j) = some x) (kn : ∀ key ∈ [0, 0, 0, 0] :: Crossing.tokenKeys, ¬ ∀ j, j < 4 → wd g (vault + 8 * j) = some (key.getD j 0))
    (quiet : g.load .b1 (.ofNat (A i + aSigner)) = some 0) : SameBytes g m (A i) (aData + vaultV3Len) := by
  have F : Foreign g (D + l) (A i) := by
    refine ⟨fun h => ne fun j hj => ?_, fun key hk h => kn key hk fun j hj => ?_⟩
    · obtain ⟨x, h1, h2⟩ := h j hj
      obtain ⟨y, h3, h4⟩ := v.owner j hj
      cases h1.symm.trans h3
      exact ⟨x, h4, h2⟩
    · obtain ⟨y, h3, h4⟩ := v.owner j hj
      rw [h4, ← h3]; exact h j hj
  have len : L i = vaultV3Len := by
    have a := (B.walked.walk.len i hi).symm.trans v.len
    have b := congrArg UInt64.toNat (Option.some.inj a)
    have most := B.walked.walk.most i hi
    rw [lit_toNat (by unfold maxLen at most; omega)] at b
    exact b
  obtain ⟨Fm, ⟨b1, b2⟩, lam⟩ := left_alone H O B r hi F
  have lam : wd m (A i + aLamports) = wd g (A i + aLamports) := by
    rcases lam with lam | ⟨rfl, e, -⟩
    · exact lam
    · obtain ⟨x, hx, nz⟩ := withdraw_signs r B
      rw [← e, quiet] at hx
      cases hx; exact absurd rfl nz
  have a3 := aLam_eq; have a4 := aLen_eq; have a5 := aData_eq; have gr := growth_eq
  rw [len] at b2
  intro x h1 h2
  by_cases c1 : x.toNat < A i + aLamports
  · exact b1 x h1 c1
  by_cases c2 : A i + aLen ≤ x.toNat
  · exact b2 x c2 (by omega)
  -- The eight bytes of the lamports are the word's, which can be read as the length after it can.
  have low := B.walked.walk.low i hi; have top := B.walked.walk.top i hi; have high := B.walked.high; have ci := input_eq
  obtain ⟨w, hw⟩ := there_before B.flat v.len (by omega) (p := A i + aLamports) (by omega) (by omega)
  obtain ⟨-, e1⟩ := load_some B.flat hw
  obtain ⟨-, e2⟩ := load_some Fm (lam.trans hw)
  have k8 : x.toNat - (A i + aLamports) < 8 := by omega
  have p1 := word_byte (memOf g).byte (.ofNat (A i + aLamports)) k8
  have p2 := word_byte (memOf m).byte (.ofNat (A i + aLamports)) k8
  have ex : UInt64.ofNat (A i + aLamports) + .ofNat (x.toNat - (A i + aLamports)) = x := by
    rw [ofNat_add, show A i + aLamports + (x.toNat - (A i + aLamports)) = x.toNat by omega, UInt64.ofNat_toNat]
  rw [← e1, ex] at p1
  rw [← e2, ex] at p2
  exact p2.symm.trans p1

/-- The premises about the runtime are met on the chains of `OneRuntime`. -/
theorem stake_isolation_on_a_chain (ch : Chain) (I : PanZk.Zkvm.SolanaSquared.Book.Dg) (B : Began g₀ g c A L D l) (r : Dispatched (ch.run I) g m op) (hi : i < c) (v : Foreign g (D + l) (A i)) :
    BodySame g m (A i) (L i) ∧ (wd m (A i + aLamports) = wd g (A i + aLamports) ∨ op = opWithdrawStake ∧ A i = A 0 ∧ num g (A i + aLamports) ≤ num m (A i + aLamports)) :=
  stake_program_touches_zero_vault_accounts (run_calls ch I) (run_owners_pay ch I) B r hi v

/-! ## A run that is written down

An operator's account that another program owns signs an unbonding of 400 out of 1000. The record and the pool are written, and all bytes of the operator's account stay. -/

namespace Runs
open Clean.Runs

def pool : Clean.Runs.Given := .acc false true (b32 7) pidB 5000 (leB 8 (word "SSQSTPOL") ++ b32 21 ++ b32 22 ++ leB 8 10 ++ leB 8 100 ++ leB 8 1000 ++ z 32 ++ [255, 6] ++ z 6)
def record_ (operator : UInt8) : Clean.Runs.Given := .acc false true (b32 7) pidB 5000 (leB 8 (word "SSQSTAKR") ++ b32 7 ++ b32 operator ++ b32 23 ++ b32 24 ++ leB 8 1000 ++ leB 8 0 ++ leB 8 0 ++ z 16 ++ [0, 255] ++ z 6)
def operator : Clean.Runs.Given := .acc true true (b32 40) (b32 50) 777 (List.replicate 90 9)

/-- The pool's stake and the record's bonded and unbonding amounts after the unbonding, and whether the operator's account has all its bytes. -/
def unbonded (as : List Clean.Runs.Given) (amount : UInt64) : Option (List UInt64 × Bool) :=
  let g := memory as ([2] ++ leB 8 amount)
  match main.eval flatRuntime statements 200 0 g with
  | .ok m => some ([(1, pTotalStake), (2, srBonded), (2, srUnbonding)].map fun (i, o) => (wd m (Clean.Runs.at_ as i + aData + o)).getD 0,
      bytesAt g (.ofNat (Clean.Runs.at_ as 0)) (Clean.Runs.Given.bytes operator).length = bytesAt m (.ofNat (Clean.Runs.at_ as 0)) (Clean.Runs.Given.bytes operator).length)
  | _ => none

#guard unbonded [operator, pool, record_ 40] 400 = some ([600, 600, 400], true)
-- Another than the record's operator is refused, and so is more than is bonded.
#guard unbonded [operator, pool, record_ 41] 400 = none
#guard unbonded [operator, pool, record_ 40] 1001 = none
end Runs

#assert_std_axioms main_dispatched stake_program_touches_zero_vault_accounts stake_leaves_vaults stake_isolation_on_a_chain

end SolanaLift.Vault.Stake
