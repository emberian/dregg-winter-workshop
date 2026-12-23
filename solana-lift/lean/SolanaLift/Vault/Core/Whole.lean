-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Core.Main
import SolanaLift.Vault.Core.EscapeFree
import SolanaLift.Vault.Core.Freeze
import SolanaLift.Vault.Core.Deposit
import SolanaLift.Vault.Core.Reclaim
import SolanaLift.Vault.Core.Open

/-!
# Every successful run of the emitted vault is a step of the model

The bytes `build` writes, read back and run by the machine from where the runtime starts it: when the run ends with success, what it did to the input's words is what one of the model's
instructions does (`deposit_run`, `settle_run`, `claim_run`, `freeze_run`, `reclaim_run`, `escape_run`, `open_run`). Nothing is asked of the input but that the runtime made it: that no account is longer
than 10 MiB (`Sized`).

What these do not say, and the runtime is trusted for: that an account's flags, owner and address in the input are its own, that only a program writes the data of the accounts it owns and
takes lamports from them, that new accounts have zero data, and that a transaction's effects are all kept or none.
-/

namespace SolanaLift.Vault.Core
open Trjitt Trjitt.Sbpf SolanaLift.Asm PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.HiddenSponge

set_option autoImplicit false

/-! ## Where the arguments are -/

theorem acct_two {g : Nat → UInt64} (h0 : g 0 = .ofNat 2) (hv : g 11 = .ofNat 16896) : acct g (g 0).toNat = 4697 + ((g 3415).toNat + 7) / 8 := by
  rw [h0]; show acct g 2 = _
  simp only [acct, hv, show (UInt64.ofNat 16896).toNat = 16896 from rfl]

theorem acct_three {g : Nat → UInt64} {l : Nat} (h0 : g 0 = .ofNat 3) (hv : g 11 = .ofNat 16896) (h1 : g 3415 = .ofNat (8 * l)) (hl : l < 2 ^ 20) :
    acct g (g 0).toNat = 4697 + l + 1292 + ((g (4697 + l + 10)).toNat + 7) / 8 := by
  have e : (UInt64.ofNat (8 * l)).toNat = 8 * l := by rw [UInt64.toNat_ofNat']; omega
  rw [h0]; show acct g 3 = _
  simp only [acct, hv, h1, e, show (UInt64.ofNat 16896).toNat = 16896 from rfl]
  rw [show 1 + 1292 + (16896 + 7) / 8 + 1292 + (8 * l + 7) / 8 = 4697 + l by omega]

theorem acct_four {g : Nat → UInt64} {l m : Nat} (h0 : g 0 = .ofNat 4) (hv : g 11 = .ofNat 16896) (h1 : g 3415 = .ofNat (8 * l)) (hl : l < 2 ^ 20) (h2 : g (4697 + l + 10) = .ofNat (8 * m)) (hm : m < 2 ^ 20) :
    5989 + l + m + 1292 ≤ acct g (g 0).toNat := by
  have e : (UInt64.ofNat (8 * l)).toNat = 8 * l := by rw [UInt64.toNat_ofNat']; omega
  have e' : (UInt64.ofNat (8 * m)).toNat = 8 * m := by rw [UInt64.toNat_ofNat']; omega
  rw [h0]; show _ ≤ acct g 4
  simp only [acct, hv, h1, e, show (UInt64.ofNat 16896).toNat = 16896 from rfl]
  rw [show 1 + 1292 + (16896 + 7) / 8 + 1292 + (8 * l + 7) / 8 = 4697 + l by omega, h2, e']
  omega

/-! ## No question is left open -/

theorem handler_free {p : Pic} {k : Nat} {i : Nat} {a : Act} (h6 : p.r6 = ia k) (h9 : p.r9 = ha 0) (hk : k < 2 ^ 26) (at_ : k = acct p.inp (p.inp 0).toNat) (hi : i < 8) (ha' : handlers[i]? = some a) :
    a.on callsOn p ≠ .stuck := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases ha'
  · exact open_free h6 (by omega)
  · exact deposit_free h6 h9 (by omega)
  · refine settle_free h6 h9 hk fun h0 h1 h2 h3 => ?_
    have := acct_four (l := 5) (m := 528) h0 h1 h2 (by decide) h3 (by decide)
    omega
  · exact claim_free h6 (by omega)
  · exact freeze_free h6 (by omega)
  · exact reclaim_free h6 (by omega)
  · exact escape_free h6 h9 (by omega)
  · exact close_free h6 (by omega)

theorem walk_one_free {c : Nat → Pic → Res Pic} {p : Pic} {a : Nat} (h6 : p.r6 = ia a) (ha : a < 2 ^ 27) : walkOne.on c p ≠ .stuck := fun h => by
  have r6 : p.reg 6 = .ok (ia a) := by rw [← h6]; rfl
  have l0 : (Ex.at_ 6 0).on p ≠ .stuck := fun h => by
    change (p.reg 6).bind (fun b => p.word (b + off 0)) = _ at h
    rw [r6, Res.bind_ok, off_zero, UInt64.add_zero] at h
    unfold Pic.word at h; rw [place_ia (by omega)] at h; dsimp only at h; split at h <;> cases h
  have l10 : (Ex.at_ 6 80).on p ≠ .stuck := fun h => by
    change (p.reg 6).bind (fun b => p.word (b + off 80)) = _ at h
    rw [r6, Res.bind_ok, show (80 : Int16) = .ofNat (8 * 10) from rfl, ia_add (by omega)] at h
    unfold Pic.word at h; rw [place_ia (by omega)] at h; dsimp only at h; split at h <;> cases h
  unfold walkOne at h
  change (Act.all [.need .eq (.imm .and (.at_ 6 0) 255) (n 255), .set 6 (plus (plus (.reg 6) (n (8 * 1292))) (.imm .lsh (.imm .rsh (.imm .add (.at_ 6 80) 7) 3) 3))]).on c p = _ at h
  rw [need_free] at h
  simp only [imm_free, n_free, l0, false_or] at h
  obtain ⟨_, -, _, -, -, h⟩ := h
  rw [all_cons_on] at h
  change (if 6 ≤ 6 ∧ 6 ≤ 9 then ((plus _ _).on p).bind fun v => Res.ok (p.set 6 v) else .stuck).bind _ = _ at h
  rw [ite_eq_left (by decide), then_free] at h
  simp only [plus_free, imm_free, reg6_free, n_free, l10, false_or, and_false, exists_false] at h
  obtain ⟨_, -, h⟩ := h
  cases h

theorem walk_free {c : Nat → Pic → Res Pic} {g : Nat → UInt64} : ∀ (m j : Nat) {p : Pic}, p.inp = g → p.r6 = ia (acct g j) → (∀ i, i < j + m → (g (acct g i + 10)).toNat ≤ 10485760) → j + m ≤ 8 →
    timesOn (walkOne.on c) 7 m p ≠ .stuck
  | 0, _, _, _, _, _, _ => by simp [timesOn]
  | m + 1, j, p, hg, h6, hl, few => fun h => by
    have le := acct_le (g := g) (j := j) fun i hi => hl i (by omega)
    simp only [timesOn, bind_stuck] at h
    rcases h with h | ⟨r, h1, h | ⟨u, -, h⟩⟩
    · exact walk_one_free h6 (by omega) h
    · cases h
    · have e := walk_one h6 (by omega) (by rw [hg]; exact hl j (by omega)) h1
      subst e
      rw [set7'] at h
      exact walk_free m (j + 1) (g := g) (p := { p with r6 := _, r7 := u - 1 }) hg (by rw [hg]; rfl) (fun i hi => hl i (by omega)) (by omega) h

theorem dispatch_free {p : Pic} : ∀ (ks : List Nat), (∀ k ∈ ks, k < 8) → (∀ k ∈ ks, p.r8.toNat = k → handled (1 + k) p ≠ .stuck) → ks.Nodup →
    (Act.all (ks.map fun k => .unless .ne (.reg 8) (n k) (.call (fHandlers + k)))).on handled p ≠ .stuck
  | [], _, _, _ => fun h => by cases h
  | k :: ks, lt, free, nd => fun h => by
    have hk := lt k List.mem_cons_self
    obtain ⟨nk, nd'⟩ := List.nodup_cons.1 nd
    have reg8 : ∀ {u : UInt64} {r : Pic}, (Ex.reg 8).on r = .ok u ↔ r.r8 = u := ok_inj
    have reg8' : ∀ {r : Pic}, (Ex.reg 8).on r = .stuck ↔ False := fun {r} => by show Res.ok _ = _ ↔ _; simp
    have kn : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat']; omega
    rw [List.map_cons, unless_free] at h
    simp only [reg8, reg8', n_free, n_ok, false_or, exists_eq_left', cmp_ne] at h
    rcases h with ⟨-, h⟩ | ⟨e, h⟩
    · exact dispatch_free ks (fun j hj => lt j (List.mem_cons_of_mem _ hj)) (fun j hj => free j (List.mem_cons_of_mem _ hj)) nd' h
    · have e : p.r8 = .ofNat k := by simpa [evalJcc64] using e
      have e' : p.r8.toNat = k := by rw [e, kn]
      rw [all_cons_on, bind_stuck] at h
      rcases h with h | ⟨r, h1, h2⟩
      · exact free k List.mem_cons_self e' h
      · have h1 : handled (1 + k) p = .ok r := h1
        have r8 : r.r8 = p.r8 := by
          unfold handled at h1
          split at h1
          · split at h1
            · obtain ⟨_, _, h1⟩ := bind_ok_iff.1 h1; cases h1; rfl
            · cases h1
          · cases h1
        refine dispatch_free ks (fun j hj => lt j (List.mem_cons_of_mem _ hj)) (fun j hj ej => ?_) nd' h2
        rw [r8, e'] at ej; subst ej; exact absurd hj nk

/-- **Whatever the input, the program's text accepts it or refuses it.** -/
theorem main_free {p : Pic} (sized : Sized p.inp) : mainF.on handled p ≠ .stuck := fun h => by
  have w0 : ∀ {q : Pic}, (w 0).on q = .stuck ↔ False := w_free (by decide)
  have set_free : ∀ {c : Nat → Pic → Res Pic} {q : Pic} {r : Nat} {e : Ex} {as : List Act}, 6 ≤ r ∧ r ≤ 9 →
      ((Act.all (.set r e :: as)).on c q = .stuck ↔ e.on q = .stuck ∨ ∃ x, e.on q = .ok x ∧ (Act.all as).on c (q.set r x) = .stuck) := fun {c q r e as} hr => by
    rw [all_cons_on]
    show (if 6 ≤ r ∧ r ≤ 9 then ((e.on q).bind fun v => Res.ok (q.set r v)) else .stuck).bind _ = _ ↔ _
    rw [ite_eq_left hr, then_free]; rfl
  unfold mainF at h
  rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.nil_append] at h
  unfold walk at h
  rw [on_all] at h
  simp only [List.cons_append, List.nil_append] at h
  rw [need_free] at h
  simp only [w0, n_free, false_or] at h
  obtain ⟨_, -, _, -, -, h⟩ := h
  rw [need_free] at h
  simp only [w0, n_free, false_or] at h
  obtain ⟨c, hc, _, hn, few, h⟩ := h
  rw [w_ok (by decide)] at hc
  obtain ⟨-, rfl⟩ := hc
  rw [n_ok] at hn
  subst hn
  rw [cmp_le] at few
  have few : (p.inp 0).toNat ≤ 8 := few
  rw [set_free (by decide)] at h
  simp only [n_free, false_or] at h
  obtain ⟨_, h1, h⟩ := h
  cases h1
  rw [set_free (by decide)] at h
  simp only [w0, false_or] at h
  obtain ⟨_, h1, h⟩ := h
  rw [w_ok (by decide)] at h1
  obtain ⟨-, rfl⟩ := h1
  rw [all_cons_on, bind_stuck] at h
  have small : ∀ i, i < 0 + (p.inp 0).toNat → (p.inp (acct p.inp i + 10)).toNat ≤ 10485760 := fun i hi => sized i (by omega)
  rcases h with h | ⟨r, h1, h⟩
  · exact walk_free (g := p.inp) (p.inp 0).toNat 0 (p := (p.set 6 (.ofNat (inputBase + 8))).set 7 (p.inp 0)) rfl rfl small (by omega) h
  obtain ⟨r1, -, -, r4, -, -⟩ := walk_all (g := p.inp) (p.inp 0).toNat 0 (p := (p.set 6 (.ofNat (inputBase + 8))).set 7 (p.inp 0)) rfl rfl small (by omega) h1
  rw [Nat.zero_add] at r4
  have kl := acct_le (g := p.inp) (j := (p.inp 0).toNat) fun i hi => sized i hi
  obtain ⟨k, hk⟩ : ∃ k, k = acct p.inp (p.inp 0).toNat := ⟨_, rfl⟩
  rw [← hk] at r4 kl
  rw [set_free (by decide)] at h
  simp only [n_free, false_or] at h
  obtain ⟨_, h2, h⟩ := h
  cases h2
  rw [set_free (by decide), x_free (p := r.set 9 (.ofNat heapBase)) (k := k) r4 (by decide) (by omega)] at h
  simp only [false_or] at h
  obtain ⟨op, -, h⟩ := h
  rw [need_free] at h
  have reg8' : ∀ {r : Pic}, (Ex.reg 8).on r = .stuck ↔ False := fun {r} => by show Res.ok _ = _ ↔ _; simp
  simp only [reg8', n_free, false_or] at h
  obtain ⟨_, -, _, -, -, h⟩ := h
  refine dispatch_free (List.range 8) (fun j hj => List.mem_range.1 hj) (fun j hj _ hs => ?_) List.nodup_range h
  unfold handled at hs
  have hj := List.mem_range.1 hj
  split at hs
  case h_2 hn => 
    have := List.getElem?_eq_none_iff.1 hn
    simp only [handlers, List.length_cons, List.length_nil] at this; omega
  rename_i a ha'
  rw [ite_eq_left (by omega), bind_stuck] at hs
  rw [show 1 + j - 1 = j by omega] at ha'
  rcases hs with hs | ⟨_, -, hs⟩
  · refine handler_free (p := (r.set 9 (.ofNat heapBase)).set 8 op) (k := k) r4 rfl (by omega) ?_ hj ha' hs
    show k = acct r.inp (r.inp 0).toNat
    rw [r1]; exact hk
  · cases hs

/-! ## Runs -/

/-- A run of the emitted vault from an input the runtime made, which ended with success. -/
structure Ran (vm v : VmState) : Prop where
  begins : Begins vm
  sized : Sized (inputOf vm)
  run : ∃ out fuel, build = .ok out ∧ runFuel out.prog defaultSyscallHandler fuel vm = .halt .ok v

/-- Where the instruction's data is: its length, then its words. -/
def argsAt (vm : VmState) : Nat := acct (inputOf vm) (inputOf vm 0).toNat

theorem Ran.handler {vm v : VmState} (R : Ran vm v) : v.getReg 0 = 0 ∧ argsAt vm < 2 ^ 26 ∧ ∃ (a : Act) (r t : Pic), handlers[(inputOf vm (argsAt vm + 1)).toNat]? = some a ∧
    r.inp = inputOf vm ∧ r.r6 = ia (argsAt vm) ∧ r.r9 = ha 0 ∧ a.on callsOn r = .ok t ∧ ∀ i, i ≤ argsAt vm + 1 → inputOf v i = t.inp i := by
  obtain ⟨out, fuel, built, h⟩ := R.run
  obtain ⟨z, k, a, r, t, hk, lt, -, h4, h5, h6, h7, h8, h9⟩ := run_ok built R.begins R.sized (main_free (p := picOf vm) R.sized) h
  subst hk
  exact ⟨z, lt, a, r, t, h4, h5, h6, h7, h8, h9⟩

theorem Holds.congr {P : Port} {L L' : UInt64} {f f' : Nat → UInt64} (h : Holds P L f) (l : L' = L) (e : ∀ i, i < 2112 → f' i = f i) : Holds P L' f' := by
  subst l
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.few, h.gap, fun i to n t a b c => (h.waits i to n t a b c).congr (fun k hk => ?_) rfl .rfl⟩
  · rw [e 0 (by decide)]; exact h.tag
  · rw [e 1 (by decide)]; exact h.frozen
  · rw [e 3 (by decide)]; exact h.held
  · rw [e 2 (by decide), e 3 (by decide)]; exact h.rent
  · exact (dgF_congr fun k hk => e _ (by omega)).trans h.root
  · rw [e 20 (by decide)]; exact h.window
  · rw [e 21 (by decide)]; exact h.lease
  · rw [e 22 (by decide)]; exact h.wind
  · rw [e 20 (by decide), e 21 (by decide), e 22 (by decide)]; exact h.bounds
  · rw [e 23 (by decide)]; exact h.settled
  · rw [e 23 (by decide)]; exact h.early
  · rw [e 24 (by decide)]; exact h.made
  · rw [e 25 (by decide)]; exact h.inbox
  · rw [e 26 (by decide)]; exact h.sum
  · rw [e 26 (by decide)]; exact h.sum62
  · rw [e 27 (by decide)]; exact h.taken
  · rw [e 29 (by decide)]; exact h.exits
  · rw [e 32 (by decide)]; exact h.left
  · have := ent_range i; unfold vaultWords queue at this; exact e _ (by omega)

theorem Records.congr {P : Port} {at_ : Nat → UInt64} {base : Nat} {r r' : Nat → UInt64} (h : Records P at_ base r) (e : ∀ i, i < 528 → r' i = r i) : Records P at_ base r' := by
  have m := h.most
  unfold exitsMost at m
  refine ⟨by rw [e 0 (by decide)]; exact h.tag, fun k hk => by rw [e _ (by omega)]; exact h.vault k hk, by rw [e 6 (by decide)]; exact h.most, by rw [e 6 (by decide), e 7 (by decide)]; exact h.left, fun i hi => ?_⟩
  rw [e 6 (by decide)] at hi
  obtain ⟨a, b⟩ := h.exits i hi
  rw [e _ (by omega), e _ (by omega), dgF_congr (f := r') (g := r) fun k hk => e _ (by omega)]
  exact ⟨a, b⟩

variable {M : Type} {Q : Asked} {N : Native M} {name : Dg} {vm v : VmState}

theorem open_lens {p q : Pic} {k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 26) (h : openF.on callsOn p = .ok q) : p.inp 0 = .ofNat 2 ∧ p.inp 11 = .ofNat 16896 ∧ p.inp 3415 = .ofNat 40 := by
  unfold openF at h
  rw [on_append] at h
  obtain ⟨r, h, -⟩ := h
  unfold openChecks shape mine sameX isClock at h
  places at h
  take_apart [] at h
  exact ⟨Eq.symm (by assumption), Eq.symm (by assumption), Eq.symm (by assumption)⟩

theorem deposit_lens {p q : Pic} {k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 26) (h : depositF.on callsOn p = .ok q) : p.inp 0 = .ofNat 2 ∧ p.inp 11 = .ofNat 16896 ∧ p.inp 3415 = .ofNat 40 := by
  unfold depositF at h
  rw [on_append] at h
  obtain ⟨r, h, -⟩ := h
  unfold depositChecks shape vaultIs mine sameX isClock at h
  places at h
  take_apart [] at h
  exact ⟨Eq.symm (by assumption), Eq.symm (by assumption), Eq.symm (by assumption)⟩

theorem reclaim_lens {p q : Pic} {k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 26) (h : reclaimF.on callsOn p = .ok q) : p.inp 0 = .ofNat 2 ∧ p.inp 11 = .ofNat 16896 := by
  unfold reclaimF pay shape vaultIs mine sameX at h
  places at h
  take_apart [] at h
  exact ⟨Eq.symm (by assumption), Eq.symm (by assumption)⟩

theorem claim_lens {p q : Pic} {k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 26) (h : claimF.on callsOn p = .ok q) : p.inp 0 = .ofNat 3 ∧ p.inp 11 = .ofNat 16896 ∧ p.inp 3415 = .ofNat 4224 := by
  unfold claimF at h
  rw [on_append] at h
  obtain ⟨r, h, -⟩ := h
  unfold claimChecks shape mine sameX sameW at h
  places at h
  take_apart [] at h
  exact ⟨Eq.symm (by assumption), Eq.symm (by assumption), Eq.symm (by assumption)⟩

theorem escape_lens {p q : Pic} {k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 26) (h : escapeF.on callsOn p = .ok q) :
    p.inp 0 = .ofNat 4 ∧ p.inp 11 = .ofNat 16896 ∧ p.inp 3415 = .ofNat 64 ∧ p.inp 4715 = .ofNat 64 := by
  unfold escapeF at h
  rw [on_append] at h
  obtain ⟨r, h, -⟩ := h
  unfold escapeChecks shape vaultIs mine sameX sameW at h
  places at h
  take_apart [] at h
  exact ⟨Eq.symm (by assumption), Eq.symm (by assumption), Eq.symm (by assumption), Eq.symm (by assumption)⟩

/-- **An opening.** -/
theorem Ran.opens (R : Ran vm v) (op : (inputOf vm (argsAt vm + 1)).toNat = 0) :
    ClockAt (inputOf vm) A1 ∧ ∃ P, Since turbo Q N name (inputOf vm (dat A1)).toNat P ∧ Holds P (inputOf v (lamports V)) (vw (inputOf v)) ∧ P.v.root = dgF (inputOf vm) (argsAt vm + 2) := by
  obtain ⟨-, hk, a, r, t, ha', hr, h6, -, h, hv⟩ := R.handler
  rw [op] at ha'
  cases ha'
  obtain ⟨l0, l1, l2⟩ := open_lens h6 hk h
  have at_ : argsAt vm = 4702 := by
    unfold argsAt; rw [← hr, acct_two l0 l1, l2]; rfl
  obtain ⟨c, P, s, hP, e, -⟩ := open_acts (Q := Q) (N := N) (name := name) (H := turbo) h6 (by omega) (by omega) h
  rw [hr] at c s e
  exact ⟨c, P, s, hP.congr (hv _ (by places; omega)) fun i hi => hv _ (by places; omega), e⟩

/-- **A deposit**, in no earlier slot than what came before it. -/
theorem Ran.deposits (R : Ran vm v) (op : (inputOf vm (argsAt vm + 1)).toNat = 1) {P : Port} {clock : Nat} (since : Since turbo Q N name clock P)
    (hP : Holds P (inputOf vm (lamports V)) (vw (inputOf vm))) (on : clock ≤ (inputOf vm (dat A1)).toNat) :
    ClockAt (inputOf vm) A1 ∧ ∃ P', Acts turbo Q N name (inputOf vm (dat A1)).toNat P [] P' ∧ Holds P' (inputOf v (lamports V)) (vw (inputOf v)) := by
  obtain ⟨-, hk, a, r, t, ha', hr, h6, h9, h, hv⟩ := R.handler
  rw [op] at ha'
  cases ha'
  obtain ⟨l0, l1, l2⟩ := deposit_lens h6 hk h
  have at_ : argsAt vm = 4702 := by
    unfold argsAt; rw [← hr, acct_two l0 l1, l2]; rfl
  obtain ⟨c, P', s, hP'⟩ := deposit_acts h6 h9 (by omega) (by omega) h since (by rw [hr]; exact hP) (by rw [hr]; exact on)
  rw [hr] at c s
  exact ⟨c, P', s, hP'.congr (hv _ (by places; omega)) fun i hi => hv _ (by places; omega)⟩

/-- **A settlement**, on what the last proof's check says. -/
theorem Ran.settles (R : Ran vm v) (op : (inputOf vm (argsAt vm + 1)).toNat = 2) {P : Port} {clock : Nat} (since : Since turbo Q N name clock P)
    (hP : Holds P (inputOf vm (lamports V)) (vw (inputOf vm))) :
    ClockAt (inputOf vm) A1 ∧ Said (inputOf vm) (argsAt vm) ∧ ∃ P', Acts turbo Q N name (inputOf vm (dat A1)).toNat P [] P' ∧ Holds P' (inputOf v (lamports V)) (vw (inputOf v)) ∧
      P'.v.root = dgF (inputOf vm) 6561 ∧ P'.v.inbox = (inputOf vm (argsAt vm + 2)).toNat ∧
      P'.v.exits = P.v.exits ++ (exitsOf (inputOf vm) (argsAt vm + 4) (inputOf vm (argsAt vm + 3)).toNat).map (fun x => (payee (dgF (inputOf vm) 6546) x.to, x.n.toNat)) ∧
      Records P' (fun i => inputOf vm (key V + i)) P.v.exits.length fun i => inputOf v (dat Core.R + i) := by
  obtain ⟨-, hk, a, r, t, ha', hr, h6, h9, h, hv⟩ := R.handler
  rw [op] at ha'
  cases ha'
  have lens : r.inp 0 = .ofNat 4 ∧ r.inp 11 = .ofNat 16896 ∧ r.inp 3415 = .ofNat 40 ∧ r.inp 4712 = .ofNat 4224 := by
    have h := h
    unfold settleF at h
    rw [← List.append_assoc, ← List.append_assoc, List.append_assoc settleChecks, on_append] at h
    obtain ⟨_, h1, -⟩ := h
    exact settle_lens h6 hk h1
  obtain ⟨l0, l1, l2, l3⟩ := lens
  have at_ : 7814 ≤ argsAt vm := by
    have := acct_four (l := 5) (m := 528) l0 l1 l2 (by decide) l3 (by decide)
    unfold argsAt; rw [← hr]; omega
  obtain ⟨c, d, P', s, hP', e1, e2, e3, rec_⟩ := settle_acts h6 h9 (by omega) at_ h since (by rw [hr]; exact hP)
  rw [hr] at c d s e1 e2 e3 rec_
  exact ⟨c, d, P', s, hP'.congr (hv _ (by places; omega)) fun i hi => hv _ (by places; omega), e1, e2, e3, rec_.congr fun i hi => hv _ (by places; omega)⟩

/-- **A claim** of an exit in a record. -/
theorem Ran.claims (R : Ran vm v) (op : (inputOf vm (argsAt vm + 1)).toNat = 3) {P : Port} (hP : Holds P (inputOf vm (lamports V)) (vw (inputOf vm))) {base : Nat}
    (hR : Records P (fun i => inputOf vm (key V + i)) base (rw1 (inputOf vm))) (now : Nat) :
    ∃ m P', Acts turbo Q N name now P [(dgF (inputOf vm) (key (A1 + room recordWords)), m)] P' ∧ Holds P' (inputOf v (lamports V)) (vw (inputOf v)) ∧
      Records P' (fun i => inputOf vm (key V + i)) base (rw1 (inputOf v)) ∧
      inputOf v (lamports (A1 + room recordWords)) = inputOf vm (lamports (A1 + room recordWords)) + .ofNat m := by
  obtain ⟨-, hk, a, r, t, ha', hr, h6, -, h, hv⟩ := R.handler
  rw [op] at ha'
  cases ha'
  obtain ⟨l0, l1, l2⟩ := claim_lens h6 hk h
  have at_ : 6517 ≤ argsAt vm := by
    unfold argsAt; rw [← hr, acct_three (l := 528) l0 l1 l2 (by decide)]; omega
  obtain ⟨m, P', s, hP', rec_, paid⟩ := claim_acts (Q := Q) (N := N) (name := name) (H := turbo) h6 (by omega) at_ h (by rw [hr]; exact hP) (by rw [hr]; exact hR) now
  rw [hr] at s rec_ paid
  exact ⟨m, P', s, hP'.congr (hv _ (by places; omega)) fun i hi => hv _ (by places; omega), rec_.congr fun i hi => hv _ (by places; omega),
    (hv _ (by places; omega)).trans paid⟩

/-- The lengths, and the first node of the vault's list of places paid. -/
theorem freeze_node {p q : Pic} {k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 26) (h : freezeF.on callsOn p = .ok q) :
    p.inp 0 = .ofNat 3 ∧ p.inp 11 = .ofNat 16896 ∧ p.inp 3415 = .ofNat 40 ∧ q.inp 4713 = .ofNat tagNode ∧ (∀ i, i < 4 → q.inp (4714 + i) = p.inp (key V + i)) ∧
      q.inp 4718 = 0 ∧ q.inp 4719 = .ofNat (2 ^ 33) := by
  unfold freezeF shape vaultIs mine sameX isClock at h
  places at h
  take_apart [] at h
  subst h
  refine ⟨Eq.symm (by assumption), Eq.symm (by assumption), Eq.symm (by assumption), by far [], fun i hi => ?_, by far []; rfl, by far []⟩
  places
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> far [Nat.reduceAdd]

/-- **A freeze.** The new node is the whole list of places paid: none is. -/
theorem Ran.freezes (R : Ran vm v) (op : (inputOf vm (argsAt vm + 1)).toNat = 4) {P : Port} {clock : Nat} (since : Since turbo Q N name clock P)
    (hP : Holds P (inputOf vm (lamports V)) (vw (inputOf vm))) :
    ClockAt (inputOf vm) A1 ∧ (∃ P', Acts turbo Q N name (inputOf vm (dat A1)).toNat P [] P' ∧ Holds P' (inputOf v (lamports V)) (vw (inputOf v)) ∧ P'.v.escaped = [] ∧
        Links (fun a b => a = (inputOf v 4718).toNat ∧ b = (inputOf v 4719).toNat) P'.v.escaped) ∧
      inputOf v 4713 = .ofNat tagNode ∧ (inputOf v 4718).toNat = 0 ∧ (inputOf v 4719).toNat = 2 ^ 33 := by
  obtain ⟨-, hk, a, r, t, ha', hr, h6, -, h, hv⟩ := R.handler
  rw [op] at ha'
  cases ha'
  obtain ⟨l0, l1, l2, n0, -, n1, n2⟩ := freeze_node h6 hk h
  have at_ : 5994 ≤ argsAt vm := by
    unfold argsAt; rw [← hr, acct_three (l := 5) l0 l1 l2 (by decide)]; omega
  obtain ⟨c, P', s, hP'⟩ := freeze_acts (Q := Q) (N := N) (name := name) (H := turbo) h6 (by omega) h (by rw [hr]; exact hP)
  rw [hr] at c s
  have live : P.v.frozen = false := by
    cases s with
    | send _ _ live => exact live
    | settle _ _ _ live => exact live
    | rest ps v' m _ _ _ =>
      generalize hq : ([] : List (Dg × Nat)) = e at m
      cases m with
      | deposit _ _ live => exact live
      | settle _ _ _ live => exact live
      | windOut live _ => exact live
      | claim | reclaim | escape | leave => cases hq
  have none_ : P'.v.escaped = [] := by
    have e := (reached_kept (port_reached since)).live live
    cases s with
    | send => exact e.2
    | settle => exact e.2
    | rest ps v' m _ _ _ =>
      generalize hq : ([] : List (Dg × Nat)) = e' at m
      cases m with
      | deposit => exact e.2
      | settle => exact e.2
      | windOut => exact e.2
      | claim | reclaim | escape | leave => cases hq
  refine ⟨c, ⟨P', s, hP'.congr (hv _ (by places; omega)) fun i hi => hv _ (by places; omega), none_, ?_⟩, (hv _ (by omega)).trans n0, ?_, ?_⟩
  · rw [none_]
    exact ⟨fun _ _ _ h1 h2 => h1.2.trans h2.2.symm, fun _ _ _ _ h1 h2 h3 => by omega, by simp⟩
  · rw [hv _ (by omega), n1]; rfl
  · rw [hv _ (by omega), n2]; rfl

/-- **A reclaim.** -/
theorem Ran.reclaims (R : Ran vm v) (op : (inputOf vm (argsAt vm + 1)).toNat = 5) {P : Port} {clock : Nat} (since : Since turbo Q N name clock P)
    (hP : Holds P (inputOf vm (lamports V)) (vw (inputOf vm))) (now : Nat) :
    ∃ m P', Acts turbo Q N name now P [(dgF (inputOf vm) (key A1), m)] P' ∧ Holds P' (inputOf v (lamports V)) (vw (inputOf v)) ∧
      inputOf v (lamports A1) = inputOf vm (lamports A1) + .ofNat m := by
  obtain ⟨-, hk, a, r, t, ha', hr, h6, -, h, hv⟩ := R.handler
  rw [op] at ha'
  cases ha'
  obtain ⟨l0, l1⟩ := reclaim_lens h6 hk h
  have at_ : 4697 ≤ argsAt vm := by unfold argsAt; rw [← hr, acct_two l0 l1]; omega
  obtain ⟨m, P', s, hP', paid⟩ := reclaim_acts h6 (by omega) at_ h since (by rw [hr]; exact hP) now
  rw [hr] at s paid
  exact ⟨m, P', s, hP'.congr (hv _ (by places; omega)) fun i hi => hv _ (by places; omega), (hv _ (by places; omega)).trans paid⟩

/-- **An escape** of an account of the settled ledger: `S` is the nodes of the vault. -/
theorem Ran.escapes (R : Ran vm v) (op : (inputOf vm (argsAt vm + 1)).toNat = 6) (asked : ∀ b ∈ escBlocks (inputOf vm) (argsAt vm), Q b.1 b.2) {P : Port} {clock : Nat}
    (since : Since turbo Q N name clock P) (hP : Holds P (inputOf vm (lamports V)) (vw (inputOf vm))) {S : Nat → Nat → Prop} (links : Links S P.v.escaped)
    (node : S (inputOf vm (dat nodeP + 5)).toNat (inputOf vm (dat nodeP + 6)).toNat) (now : Nat) :
    ∃ i m P', Acts turbo Q N name now P [(dgF (inputOf vm) (key escTo), m)] P' ∧ Holds P' (inputOf v (lamports V)) (vw (inputOf v)) ∧ i = slotOf (dgF (inputOf vm) (key escTo)) ∧
      Links (linked S (inputOf vm (dat nodeP + 5)).toNat (inputOf vm (dat nodeP + 6)).toNat (i + 1)) P'.v.escaped ∧
      (inputOf v (dat nodeP + 6)).toNat = i + 1 ∧ (inputOf v (dat nodeN + 5)).toNat = i + 1 ∧ inputOf v (dat nodeN + 6) = inputOf vm (dat nodeP + 6) ∧
      inputOf v (dat nodeN) = .ofNat tagNode ∧ inputOf v (lamports escTo) = inputOf vm (lamports escTo) + .ofNat m := by
  obtain ⟨-, hk, a, r, t, ha', hr, h6, h9, h, hv⟩ := R.handler
  rw [op] at ha'
  cases ha'
  obtain ⟨l0, l1, l2, l3⟩ := escape_lens h6 hk h
  have at_ : 7297 ≤ argsAt vm := by
    have := acct_four (l := 8) (m := 8) l0 l1 l2 (by decide) l3 (by decide)
    unfold argsAt; rw [← hr]; omega
  obtain ⟨i, m, P', s, hP', e1, e2, e3, e4, e5, e6, e7⟩ := escape_acts h6 h9 (by omega) at_ h (by rw [hr]; exact asked) since (by rw [hr]; exact hP) links (by rw [hr]; exact node) now
  rw [hr] at s e1 e2 e5 e7
  exact ⟨i, m, P', s, hP'.congr (hv _ (by places; omega)) fun i hi => hv _ (by places; omega), e1, e2, by rw [hv _ (by places; omega)]; exact e3, by rw [hv _ (by places; omega)]; exact e4,
    (hv _ (by places; omega)).trans e5, (hv _ (by places; omega)).trans e6, (hv _ (by places; omega)).trans e7⟩

/-- **A closing** of a record: only one whose every exit is claimed. -/
theorem Ran.closes (R : Ran vm v) (op : (inputOf vm (argsAt vm + 1)).toNat = 7) {P : Port} {at_ : Nat → UInt64} {base : Nat} (hR : Records P at_ base fun i => inputOf vm (dat V + i)) :
    ∀ i, i < (inputOf vm (dat V + 6)).toNat → base + i ∈ P.v.claimed := by
  obtain ⟨-, hk, a, r, t, ha', hr, h6, -, h, -⟩ := R.handler
  rw [op] at ha'
  cases ha'
  have := close_ok h6 (by omega) h (P := P) (at_ := at_) (base := base) (by rw [hr]; exact hR)
  rwa [hr] at this

#assert_std_axioms main_free Ran.opens Ran.deposits Ran.settles Ran.claims Ran.freezes Ran.reclaims Ran.escapes Ran.closes

end SolanaLift.Vault.Core
