-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Core.Port

/-!
# A run of the program

`run_ok`: where the machine runs the emitted program on an input and ends with success, one handler accepted that input, with `r6` at the instruction's data and the
words it left in the input; and where a handler accepts and the units are there, the run ends with success.
-/

namespace SolanaLift.Vault.Core
open Trjitt Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

/-! ## The accounts, one after another -/

/-- Where account `j` begins. -/
def acct (g : Nat → UInt64) : Nat → Nat
  | 0 => 1
  | j + 1 => acct g j + 1292 + ((g (acct g j + 10)).toNat + 7) / 8

/-- No account is longer than the runtime lets one be, 10 MiB. -/
def Sized (g : Nat → UInt64) : Prop := ∀ j, j < (g 0).toNat → (g (acct g j + 10)).toNat ≤ 10485760

theorem acct_le {g : Nat → UInt64} : ∀ {j : Nat}, (∀ i, i < j → (g (acct g i + 10)).toNat ≤ 10485760) → acct g j ≤ 1 + 1312013 * j
  | 0, _ => Nat.le_refl _
  | j + 1, h => by
    have := acct_le (j := j) fun i hi => h i (by omega)
    have := h j (by omega)
    simp only [acct]; omega

theorem next_acct {a : Nat} {l : UInt64} (ha : a < 2 ^ 28) (hl : l.toNat ≤ 10485760) :
    ia a + UInt64.ofNat (8 * 1292) + Imm.val .lsh (Imm.val .rsh (Imm.val .add l 7) 3) 3 = ia (a + 1292 + (l.toNat + 7) / 8) := by
  have e1 : (Imm.val .add l 7).toNat = l.toNat + 7 := by
    show (l + sext32To64 7).toNat = _
    rw [show sext32To64 7 = 7 by decide, UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have e2 : (Imm.val .rsh (Imm.val .add l 7) 3).toNat = (l.toNat + 7) / 8 := by
    show (_ >>> (sext32To64 3 &&& 63)).toNat = _
    rw [show (sext32To64 3 &&& 63) = 3 by decide, UInt64.toNat_shiftRight, e1, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftRight_eq_div_pow]
  have e3 : (Imm.val .lsh (Imm.val .rsh (Imm.val .add l 7) 3) 3).toNat = 8 * ((l.toNat + 7) / 8) := by
    show (_ <<< (sext32To64 3 &&& 63)).toNat = _
    rw [show (sext32To64 3 &&& 63) = 3 by decide, UInt64.toNat_shiftLeft, e2, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq]; omega
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_add, e3, ia_nat (by omega), ia_nat (by omega), UInt64.toNat_ofNat']
  simp only [inputBase]; omega

/-- The step of `walk`. -/
def walkOne : Act := .seq (.need .eq (.imm .and (.at_ 6 0) 255) (n 255)) (.set 6 (plus (plus (.reg 6) (n (8 * 1292))) (.imm .lsh (.imm .rsh (.imm .add (.at_ 6 80) 7) 3) 3)))

theorem set7' (p : Pic) (u : UInt64) : p.set 7 u = { p with r7 := u } := rfl

theorem walk_one {c : Nat → Pic → Res Pic} {p q : Pic} {a : Nat} (h6 : p.r6 = ia a) (ha : a < 2 ^ 27) (hl : (p.inp (a + 10)).toNat ≤ 10485760) (h : walkOne.on c p = .ok q) :
    q = { p with r6 := ia (a + 1292 + ((p.inp (a + 10)).toNat + 7) / 8) } := by
  have r6 : p.reg 6 = .ok (ia a) := by rw [← h6]; rfl
  have l0 : p.word (ia a + off 0) = if a < p.size then .ok (p.inp a) else .refuse := by
    rw [off_zero, UInt64.add_zero]; unfold Pic.word; rw [place_ia (by omega)]
  have l10 : p.word (ia a + off 80) = if a + 10 < p.size then .ok (p.inp (a + 10)) else .refuse := by
    rw [show (80 : Int16) = .ofNat (8 * 10) from rfl, ia_add (by omega)]; unfold Pic.word; rw [place_ia (by omega)]
  unfold walkOne at h
  rw [seq_ok] at h
  obtain ⟨r, h1, h2⟩ := h
  rw [need_ok] at h1
  obtain ⟨_, -, _, -, -, rfl⟩ := h1
  change (if 6 ≤ 6 ∧ 6 ≤ 9 then _ else _) = _ at h2
  rw [ite_eq_left (by decide), bind_ok_iff] at h2
  obtain ⟨u, h1, h2⟩ := h2
  cases h2
  simp only [plus_ok, imm_ok, n_ok, reg6_ok] at h1
  obtain ⟨_, ⟨_, rfl, _, rfl, rfl⟩, _, ⟨_, ⟨_, ⟨l, hl', rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h1
  change (p.reg 6).bind (fun b => p.word (b + off 80)) = _ at hl'
  rw [r6, Res.bind_ok, l10, if_ok, ok_inj] at hl'
  obtain ⟨-, rfl⟩ := hl'
  show { p with r6 := _ } = _
  rw [h6, next_acct (by omega) hl]
  rfl

theorem walk_all {c : Nat → Pic → Res Pic} {g : Nat → UInt64} : ∀ (m j : Nat) {p q : Pic}, p.inp = g → p.r6 = ia (acct g j) → (∀ i, i < j + m → (g (acct g i + 10)).toNat ≤ 10485760) → j + m ≤ 8 →
    timesOn (walkOne.on c) 7 m p = .ok q → q.inp = g ∧ q.size = p.size ∧ q.heap = p.heap ∧ q.r6 = ia (acct g (j + m)) ∧ q.r8 = p.r8 ∧ q.r9 = p.r9
  | 0, j, p, q, hg, h6, _, _, h => by cases h; exact ⟨hg, rfl, rfl, h6, rfl, rfl⟩
  | m + 1, j, p, q, hg, h6, hl, few, h => by
    simp only [timesOn, bind_ok_iff] at h
    obtain ⟨r, h1, u, -, h⟩ := h
    have := acct_le (g := g) (j := j) fun i hi => hl i (by omega)
    have e := walk_one h6 (by omega) (by rw [hg]; exact hl j (by omega)) h1
    subst e
    rw [set7'] at h
    have := walk_all m (j + 1) (g := g) (p := { p with r6 := _, r7 := u - 1 }) hg (by rw [hg]; rfl) (fun i hi => hl i (by omega)) (by omega) h
    rwa [show j + 1 + m = j + (m + 1) by omega] at this

/-! ## The dispatch -/

/-- A handler, called: what it leaves of the memory, with the caller's registers. -/
def handled (f : Nat) (p : Pic) : Res Pic :=
  match handlers[f - 1]? with
  | some a => if 1 ≤ f then (a.on callsOn p).bind fun q => .ok { q with r6 := p.r6, r7 := p.r7, r8 := p.r8, r9 := p.r9 } else .stuck
  | none => .stuck

theorem Pic.Of.enter {p : Pic} {s : St} (h : p.Of s) : p.Of s.enter :=
  ⟨h.small, h.on, h.off_, h.word, h.hon, h.hword, (rg_enter (by decide)).trans h.h6, (rg_enter (by decide)).trans h.h7, (rg_enter (by decide)).trans h.h8, (rg_enter (by decide)).trans h.h9⟩

theorem Pic.Of.leave {p q : Pic} {s t : St} (h : p.Of s) (k : q.Of t) : ({ q with r6 := p.r6, r7 := p.r7, r8 := p.r8, r9 := p.r9 } : Pic).Of (s.leave t) :=
  ⟨k.small, k.on, k.off_, k.word, k.hon, k.hword, (leave_rg s t (by decide) (by decide)).trans h.h6, (leave_rg s t (by decide) (by decide)).trans h.h7,
    (leave_rg s t (by decide) (by decide)).trans h.h8, (leave_rg s t (by decide) (by decide)).trans h.h9⟩

theorem handled_sound (f : Nat) (p : Pic) (s : St) (h : p.Of s) : Says Pic.Of (handled f p) (calls program 12 f s) := by
  unfold handled
  split
  case h_2 => exact trivial
  rename_i a ha
  split
  case isFalse => exact trivial
  rename_i hf
  have at_ : program[f]? = some a := by
    obtain ⟨j, rfl⟩ : ∃ j, f = j + 1 := ⟨f - 1, by omega⟩
    have lt := (List.getElem?_eq_some_iff.1 ha).1
    have ha : handlers[j]? = some a := ha
    have lt : j < handlers.length := lt
    show (mainF :: (handlers ++ [compressF fRound, roundF]))[j + 1]? = _
    rw [List.getElem?_cons_succ, List.getElem?_append_left lt]; exact ha
  rw [calls_at at_]
  have := (run_sound 9 a h.enter).bind (R' := Pic.Of) (f := fun q => .ok { q with r6 := p.r6, r7 := p.r7, r8 := p.r8, r9 := p.r9 }) (g := fun t => some (s.leave t))
    fun q t k => ⟨_, rfl, h.leave k⟩
  rwa [show ((a.evalWith (calls program (9 + 2)) s.enter).bind fun t => some (s.leave t)) = (a.evalWith (calls program 11) s.enter).map s.leave by
    show Option.bind _ _ = _; cases a.evalWith (calls program 11) s.enter <;> rfl] at this

theorem dispatch {p q : Pic} : ∀ (ks : List Nat), ks.Nodup → (∀ k ∈ ks, k < 8) → (Act.all (ks.map fun k => .unless .ne (.reg 8) (n k) (.call (fHandlers + k)))).on handled p = .ok q →
    (p.r8.toNat ∉ ks ∧ q = p) ∨ (p.r8.toNat ∈ ks ∧ handled (1 + p.r8.toNat) p = .ok q)
  | [], _, _, h => by cases h; exact .inl ⟨by simp, rfl⟩
  | k :: ks, nd, lt, h => by
    have hk := lt k List.mem_cons_self
    obtain ⟨nk, nd'⟩ := List.nodup_cons.1 nd
    have reg8 : ∀ {u : UInt64} {r : Pic}, (Ex.reg 8).on r = .ok u ↔ r.r8 = u := ok_inj
    rw [List.map_cons, on_unless] at h
    simp only [reg8, n_ok, exists_eq_left', cmp_ne] at h
    have kn : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat']; omega
    rcases h with ⟨ne, h⟩ | ⟨e, h⟩
    · have ne' : p.r8.toNat ≠ k := fun e => ne (UInt64.toNat_inj.mp (by rw [kn]; exact e))
      rcases dispatch ks nd' (fun j hj => lt j (List.mem_cons_of_mem _ hj)) h with ⟨a, b⟩ | ⟨a, b⟩
      · exact .inl ⟨by simp [ne', a], b⟩
      · exact .inr ⟨List.mem_cons_of_mem _ a, b⟩
    · have e : p.r8 = .ofNat k := by simpa [evalJcc64] using e
      have e' : p.r8.toNat = k := by rw [e, kn]
      rw [all_cons_on, bind_ok_iff] at h
      obtain ⟨r, h1, h2⟩ := h
      have h1 : handled (1 + k) p = .ok r := h1
      have r8 : r.r8 = p.r8 := by
        unfold handled at h1
        split at h1
        · split at h1
          · obtain ⟨_, _, h1⟩ := bind_ok_iff.1 h1; cases h1; rfl
          · cases h1
        · cases h1
      rcases dispatch ks nd' (fun j hj => lt j (List.mem_cons_of_mem _ hj)) h2 with ⟨a, rfl⟩ | ⟨a, -⟩
      · exact .inr ⟨by simp [e'], by rw [e']; exact h1⟩
      · rw [r8, e'] at a; exact absurd a nk

theorem on_set {c : Nat → Pic → Res Pic} {p q : Pic} {r : Nat} (hr : 6 ≤ r ∧ r ≤ 9) {e : Ex} {as : List Act} :
    (Act.all (.set r e :: as)).on c p = .ok q ↔ ∃ v, e.on p = .ok v ∧ (Act.all as).on c (p.set r v) = .ok q := by
  rw [all_cons_on, bind_ok_iff]
  show (∃ a, (if 6 ≤ r ∧ r ≤ 9 then (e.on p).bind fun v => .ok (p.set r v) else .stuck) = .ok a ∧ _) ↔ _
  simp only [hr, and_self, ite_true, bind_ok_iff, ok_inj]
  exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, h⟩ => ⟨v, hv, h⟩, fun ⟨v, hv, h⟩ => ⟨_, ⟨v, hv, rfl⟩, h⟩⟩

theorem on_loop7 {c : Nat → Pic → Res Pic} {p q : Pic} {s : Act} {as : List Act} :
    (Act.all (.loop 7 s :: as)).on c p = .ok q ↔ ∃ r, timesOn (s.on c) 7 p.r7.toNat p = .ok r ∧ (Act.all as).on c r = .ok q := by
  rw [all_cons_on, bind_ok_iff]; exact Iff.rfl

/-- No act changes how long the input is. -/
theorem put_size {p q : Pic} {a u : UInt64} (h : p.put a u = .ok q) : q.size = p.size := by
  unfold Pic.put at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl
  · cases h

theorem times_size {f : Pic → Res Pic} (hf : ∀ p q, f p = .ok q → q.size = p.size) (r : Nat) : ∀ (n : Nat) (p q : Pic), timesOn f r n p = .ok q → q.size = p.size
  | 0, _, _, h => by cases h; rfl
  | n + 1, p, q, h => by
    simp only [timesOn, bind_ok_iff] at h
    obtain ⟨s, h1, v, -, h⟩ := h
    have e1 := hf _ _ h1
    have e2 := times_size hf r n _ _ h
    exact e2.trans e1

theorem on_size {c : Nat → Pic → Res Pic} (hc : ∀ f p q, c f p = .ok q → q.size = p.size) : ∀ (a : Act) (p q : Pic), a.on c p = .ok q → q.size = p.size
  | .nop, _, _, h => by cases h; rfl
  | .seq a b, p, q, h => by
    obtain ⟨r, h1, h2⟩ := bind_ok_iff.1 h
    exact (on_size hc b _ _ h2).trans (on_size hc a _ _ h1)
  | .set r e, p, q, h => by
    simp only [Act.on] at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_iff.1 h; cases h; rfl
    · cases h
  | .put a v, p, q, h => by
    obtain ⟨_, _, h⟩ := bind_ok_iff.1 h
    obtain ⟨_, _, h⟩ := bind_ok_iff.1 h
    exact put_size h
  | .putAt r o v, p, q, h => by
    obtain ⟨_, _, h⟩ := bind_ok_iff.1 h
    obtain ⟨_, _, h⟩ := bind_ok_iff.1 h
    exact put_size h
  | .need op x y, p, q, h => by obtain ⟨_, _, _, _, _, rfl⟩ := need_ok.1 h; rfl
  | .unless op x y b, p, q, h => by
    rw [unless_on] at h
    obtain ⟨_, _, h⟩ := bind_ok_iff.1 h
    obtain ⟨_, _, h⟩ := bind_ok_iff.1 h
    split at h
    · cases h; rfl
    · exact on_size hc b _ _ h
  | .loop r b, p, q, h => by
    simp only [Act.on] at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_iff.1 h
      exact times_size (on_size hc b) r _ _ _ h
    · cases h
  | .call f, p, q, h => hc f p q h

theorem handled_size (f : Nat) (p q : Pic) (h : handled f p = .ok q) : q.size = p.size := by
  unfold handled at h
  split at h
  · split at h
    · obtain ⟨t, ht, h⟩ := bind_ok_iff.1 h
      cases h
      show t.size = p.size
      refine on_size (c := callsOn) (fun f p q h => ?_) _ _ _ ht
      unfold callsOn at h
      split at h
      · unfold hashOn at h
        split at h
        · split at h
          · cases h; rfl
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem main_size {p q : Pic} (h : mainF.on handled p = .ok q) : q.size = p.size := on_size handled_size _ _ _ h

/-- **What the program accepts, on words**: the instruction's first word names a handler, and it accepts, `r6` being at the instruction's data. -/
theorem main_ok {p q : Pic} (sized : Sized p.inp) (h : mainF.on handled p = .ok q) :
    ∃ (k : Nat) (a : Act) (r t : Pic), k = acct p.inp (p.inp 0).toNat ∧ k < 2 ^ 26 ∧ (p.inp (k + 1)).toNat < 8 ∧ handlers[(p.inp (k + 1)).toNat]? = some a ∧ k + 1 < p.size ∧
      r.inp = p.inp ∧ r.size = p.size ∧ r.r6 = ia k ∧ r.r9 = ha 0 ∧ a.on callsOn r = .ok t ∧ q.inp = t.inp ∧ q.size = t.size := by
  unfold mainF at h
  rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.nil_append] at h
  unfold walk at h
  rw [on_all] at h
  simp only [List.cons_append, List.nil_append] at h
  rw [on_need] at h
  obtain ⟨c, hc, _, -, -, h⟩ := h
  rw [on_need] at h
  obtain ⟨c', hc', _, he, few, h⟩ := h
  rw [w_ok (by decide)] at hc hc'
  obtain ⟨-, rfl⟩ := hc
  obtain ⟨-, rfl⟩ := hc'
  rw [n_ok] at he
  subst he
  rw [cmp_le] at few
  have few : (p.inp 0).toNat ≤ 8 := few
  rw [on_set (by decide)] at h
  obtain ⟨_, h1, h⟩ := h
  cases h1
  rw [on_set (by decide)] at h
  obtain ⟨c, h1, h⟩ := h
  rw [w_ok (by decide)] at h1
  obtain ⟨-, rfl⟩ := h1
  rw [on_loop7] at h
  obtain ⟨r, h1, h⟩ := h
  obtain ⟨r1, r2, -, r4, -, -⟩ := walk_all (g := p.inp) (p.inp 0).toNat 0 (p := (p.set 6 (.ofNat (inputBase + 8))).set 7 (p.inp 0)) rfl rfl
    (fun i hi => sized i (by omega)) (by omega) h1
  rw [Nat.zero_add] at r4
  have kl := acct_le (g := p.inp) (j := (p.inp 0).toNat) fun i hi => sized i hi
  obtain ⟨k, hk⟩ : ∃ k, k = acct p.inp (p.inp 0).toNat := ⟨_, rfl⟩
  rw [← hk] at r4 kl
  rw [on_set (by decide)] at h
  obtain ⟨_, h2, h⟩ := h
  cases h2
  rw [on_set (by decide)] at h
  obtain ⟨op, h2, h⟩ := h
  rw [x_ok (p := r.set 9 (.ofNat heapBase)) (k := k) r4 (by decide) (by omega)] at h2
  obtain ⟨sz, h2⟩ := h2
  have h2 : r.inp (k + 1) = op := h2
  rw [on_need] at h
  obtain ⟨o', ho, _, hn, lt, h⟩ := h
  have ho : op = o' := ok_inj.1 ho
  subst ho
  rw [n_ok] at hn
  subst hn
  rw [cmp_lt] at lt
  have lt : op.toNat < 8 := lt
  rcases dispatch (List.range 8) List.nodup_range (fun j hj => List.mem_range.1 hj) h with ⟨no, -⟩ | ⟨-, hd⟩
  · exact absurd (List.mem_range.2 lt) no
  · have hd : handled (1 + op.toNat) ((r.set 9 (.ofNat heapBase)).set 8 op) = .ok q := hd
    unfold handled at hd
    split at hd
    case h_2 => cases hd
    rename_i a ha'
    rw [ite_eq_left (by omega), bind_ok_iff] at hd
    obtain ⟨t, ht, hq⟩ := hd
    cases hq
    rw [show 1 + op.toNat - 1 = op.toNat by omega] at ha'
    rw [← r1] at hk ⊢
    exact ⟨k, a, (r.set 9 (.ofNat heapBase)).set 8 op, t, hk, by omega, by rw [h2]; exact lt, by rw [h2]; exact ha', r2 ▸ sz, rfl, r2, r4, rfl, ht, rfl, rfl⟩

/-! ## The machine -/

/-- The input of the machine `vm`, as words. -/
def inputOf (vm : VmState) : Nat → UInt64 := fun i => get64 (memOf vm.mem).byte (ia i)

/-- The runtime starts the program so: at its entry, with no frames, eleven registers, 32 KB of heap and the usual regions. -/
structure Begins (vm : VmState) : Prop where
  pc : vm.pc = 0
  frames : vm.frames = #[]
  regs : vm.regs.size = 11
  flat : Flat vm.mem
  heap : 1024 ≤ vm.mem.heap.data.size

def picOf (vm : VmState) : Pic := ⟨inputOf vm, vm.mem.input.data.size / 8, fun _ => none, vm.getReg 6, vm.getReg 7, vm.getReg 8, vm.getReg 9⟩

theorem picOf_of {vm : VmState} (B : Begins vm) : (picOf vm).Of (stOf vm) := by
  have F := B.flat
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize; have := B.heap
  have add : ∀ (a i : UInt64), a.toNat < 2 ^ 40 → i < 8 → (a + i).toNat = a.toNat + i.toNat ∧ i.toNat < 8 := fun a i ha hi => by
    have := UInt64.lt_iff_toNat_lt.mp hi; simp only [UInt64.reduceToNat] at this
    rw [UInt64.toNat_add]; omega
  have inp : ∀ i, i < 2 ^ 29 → (ia i).toNat = 0x400000000 + 8 * i := fun i h => ia_nat h
  have hp : ∀ j, j < 128 → (ha j).toNat = 0x300000000 + 8 * j := fun j h => ha_nat h
  refine ⟨by show vm.mem.input.data.size / 8 ≤ _; omega, fun i hi => ?_, fun i hi hi' => ?_, fun i _ => rfl, fun j hj => ?_, fun j v _ h => (by cases h), rfl, rfl, rfl, rfl⟩
  · have hi : i < vm.mem.input.data.size / 8 := hi
    have e := inp i (by omega)
    constructor <;> intro j hj <;> obtain ⟨a, b⟩ := add (ia i) j (by omega) hj
    · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inl ⟨by omega, by omega⟩)
  · have hi : vm.mem.input.data.size / 8 ≤ i := hi
    have e := inp i hi'
    obtain ⟨a, b⟩ := add (ia i) 7 (by omega) (by decide)
    simp only [UInt64.reduceToNat] at a
    constructor <;> intro h <;> have := h 7 (by decide) <;> simp only [stOf, memOf, inStack, inInput, inHeap, inRo] at this <;> omega
  · have e := hp j hj
    constructor <;> intro i hi <;> obtain ⟨a, b⟩ := add (ha j) i (by omega) hi
    · exact .inr (.inr (.inl ⟨by omega, by omega⟩))
    · exact .inr (.inr ⟨by omega, by omega⟩)

theorem Sim.start {vm : VmState} (B : Begins vm) : Sim vm (stOf vm) := ⟨B.regs, fun _ _ _ => rfl, B.flat, rfl⟩

theorem main_says {vm : VmState} (B : Begins vm) : Says Pic.Of (mainF.on handled (picOf vm)) (evalMain program (stOf vm)) :=
  Act.on_sound (fun f p s h => handled_sound f p s h) mainF (picOf_of B)

/-- **A run of the emitted program that ends with success is a handler's acceptance**, where the words leave no question open (`Whole.open_question`: they never do). -/
theorem run_ok {out : Assembled} (built : build = .ok out) {vm v : VmState} {fuel : Nat} (B : Begins vm) (sized : Sized (inputOf vm)) (free : mainF.on handled (picOf vm) ≠ .stuck)
    (h : runFuel out.prog defaultSyscallHandler fuel vm = .halt .ok v) : v.getReg 0 = 0 ∧
    ∃ (k : Nat) (a : Act) (r t : Pic), k = acct (inputOf vm) (inputOf vm 0).toNat ∧ k < 2 ^ 26 ∧ (inputOf vm (k + 1)).toNat < 8 ∧ handlers[(inputOf vm (k + 1)).toNat]? = some a ∧
      r.inp = inputOf vm ∧ r.r6 = ia k ∧ r.r9 = ha 0 ∧ a.on callsOn r = .ok t ∧ ∀ i, i ≤ k + 1 → inputOf v i = t.inp i := by
  have P := build_is built
  obtain ⟨e, he, -, S, z⟩ := (accepts_iff P program_fine (by decide) (Sim.start B) B.pc B.frames).1 fuel v h
  refine ⟨z, ?_⟩
  have M := main_says B
  rw [he] at M
  cases hm : mainF.on handled (picOf vm) with
  | stuck => exact absurd hm free
  | refuse => rw [hm] at M; cases M
  | ok q =>
    rw [hm] at M
    obtain ⟨e', h1, R⟩ := M
    cases h1
    have sq : q.size = (picOf vm).size := main_size hm
    obtain ⟨k, a, r, t, h1, h2, h3, h4, sz, h5, -, h7, h8, h9, h10, h11⟩ := main_ok (p := picOf vm) sized hm
    refine ⟨k, a, r, t, h1, h2, h3, h4, h5, h7, h8, h9, fun i hi => ?_⟩
    unfold inputOf
    rw [S.mem, R.word i (by rw [sq]; omega), h10]

/-- **Where the words are accepted and the units are there, the run ends with success.** -/
theorem run_accepts {out : Assembled} (built : build = .ok out) {vm : VmState} {q : Pic} (B : Begins vm) (h : mainF.on handled (picOf vm) = .ok q)
    (units : (costMain program (stOf vm) : Int) ≤ vm.cu.toInt) :
    ∃ v, runFuel out.prog defaultSyscallHandler (costMain program (stOf vm)) vm = .halt .ok v ∧ v.getReg 0 = 0 ∧ ∀ i, i < q.size → inputOf v i = q.inp i := by
  have M := main_says B
  rw [h] at M
  obtain ⟨t, ht, R⟩ := M
  obtain ⟨v, hv, S, z, -⟩ := (accepts_iff (build_is built) program_fine (by decide) (Sim.start B) B.pc B.frames).2 t ht units
  exact ⟨v, hv, z, fun i hi => by unfold inputOf; rw [S.mem]; exact R.word i hi⟩

#assert_std_axioms run_ok run_accepts

end SolanaLift.Vault.Core
