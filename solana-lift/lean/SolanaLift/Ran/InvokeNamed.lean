-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvokeWent

/-!
# The accounts that an invocation names, by the addresses of their headers

The vault's proofs say of an invocation where its pointers go. `named_`: when the pointers that are different lead to addresses that are different (`Distinct`), account `i` of the callee is the one whose header is where the pointers of
place `i` go, two places have the same account when they have the same header, and the caller's copy that the runtime found is at that header.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm
open SolanaLift.Vault hiding bytesAt
open Svm Svm.Sys SolanaLift.Layout SolanaLift.Refine SolanaLift.Path

set_option autoImplicit false
attribute [local irreducible] near

/-- **No two pointers have one key**: where the pointers to the keys of two accounts of the instruction are different, the 32 bytes that they lead to are different. `vs` are the registers of the call. -/
def Distinct (vs : List UInt64) (g : Sbpf.GuestMem) : Prop :=
  ∀ M n, wd g ((vs.getD 0 0).toNat + 8) = some M → wd g ((vs.getD 0 0).toNat + 16) = some n → ∀ i j, i < n.toNat → j < n.toNat → ∀ p q, wd g (M.toNat + 16 * i) = some p → wd g (M.toNat + 16 * j) = some q → p ≠ q →
    ∃ k, k < 32 ∧ (memOf g).byte (p + .ofNat k) ≠ (memOf g).byte (q + .ofNat k)

section
variable {m : Memory} {g : Sbpf.GuestMem}

theorem ofNat_same {a b : Nat} (h : UInt64.ofNat a = UInt64.ofNat b) (o : Nat) : UInt64.ofNat (a + o) = UInt64.ofNat (b + o) := by rw [← ofNat_plus, ← ofNat_plus, h]

theorem back_nat (a : Nat) : UInt64.ofNat (UInt64.ofNat a).toNat = UInt64.ofNat a := UInt64.ofNat_toNat

theorem nat_same {a b : Nat} (h : UInt64.ofNat a = UInt64.ofNat b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a = b := by
  have := congrArg UInt64.toNat h
  rwa [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem Has.at {a b : Nat} {x : ByteArray} (h : Has m a x) (e : UInt64.ofNat a = UInt64.ofNat b) : Has m b x := fun i hi => by rw [← ofNat_same e]; exact h i hi

theorem Has.unique {a : Nat} {x y : ByteArray} (h : Has m a x) (k : Has m a y) (sz : x.size = y.size) : x = y :=
  Cpi.ba_ext sz fun i hi => (h i hi).2.symm.trans (k i (by omega)).2

/-- What is said of a word that was read is so. -/
theorem said {w : Sbpf.MemWidth} {a b : Nat} {v x : UInt64} (h : Says g w b v) (e : UInt64.ofNat a = UInt64.ofNat b) (r : g.load w (.ofNat a) = some x) : x = v := h x (by rw [← e]; exact r)

theorem key_eq {k k' : Pubkey} (h : k.bytes = k'.bytes) : k = k' := by cases k; cases k'; simp only at h; subst h; rfl

theorem index_found {T : TxnCtx} {k : Pubkey} {i : Nat} (h : T.keys.findIdx? (· = k) = some i) : T.keys[i]? = some k := by
  obtain ⟨h1, h2, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 h
  rw [Array.getElem?_eq_getElem h1]; simpa using h2
end

variable {c : Course}

/-- What the vault's proofs say of the accounts of an invocation: there are `n`, the pointers of place `i` go to the header at `a i`, and it is given to be written when `w i`. -/
structure Points (g : Sbpf.GuestMem) (ix infos metas n : Nat) (a : Nat → Nat) (w : Nat → Bool) : Prop where
  list : Says g .b8 (ix + 8) (.ofNat metas)
  count : Says g .b8 (ix + 16) (.ofNat n)
  few : n < 2 ^ 63
  place : ∀ i, i < n → a i < 2 ^ 42
  key : ∀ i, i < n → Says g .b8 (metas + 16 * i) (.ofNat (a i + 8))
  writable : ∀ i, i < n → Says g .b1 (metas + 16 * i + 8) (if w i then 1 else 0)
  info : ∀ i, i < n → Says g .b8 (infos + 56 * i) (.ofNat (a i + 8))

/-- **Account `i` of the callee**, where the caller's pointers go. -/
structure Is (callee : InstrInfo) (T : TxnCtx) (instr : InstrInfo) (n : Nat) (a : Nat → Nat) (w : Nat → Bool) (I : Nat → Nat) (m : Memory) : Prop where
  size : callee.accounts.size = n
  idx : ∀ i, i < n → idxOf callee i = I i
  acct : ∀ i, i < n → ∃ x, callee.accounts[i]? = some x ∧ x.indexInTxn = I i ∧ (x.isWritable = true ↔ ∃ j, j < n ∧ w j = true ∧ a j = a i)
  same : ∀ i j, i < n → j < n → (I i = I j ↔ a i = a j)
  caller : ∀ i, i < n → ∃ x k, callee.accounts[i]? = some x ∧ x.indexInCaller < instr.accounts.size ∧
    Layout.Fresh instr x.indexInCaller ∧ idxOf instr x.indexInCaller = I i ∧ T.keys[I i]? = some k ∧
    Has m (a i + 8) k.bytes

theorem named_ {s s' : VmState} {e : InvokeCtx} {ci : CpiInstr} {M : Nat} {keys : Array ByteArray} {callee : InstrInfo} {cas : Array CallerAccount} {U : TxnCtx} {u : Nat} {m' : Memory} (o : One s.mem) (low : Lower c.rp.program.memCfg) (B : CameBack c s e s' ci M keys callee cas U u m')
    {ix infos metas n : Nat} {a : Nat → Nat} {w : Nat → Bool} (r1 : s.getReg 1 = .ofNat ix) (r2 : s.getReg 2 = .ofNat infos) (r3 : s.getReg 3 = .ofNat n) (P : Points (guest s.mem) ix infos metas n a w) (D : Distinct [s.getReg 1] (guest s.mem)) :
    ∃ I : Nat → Nat, Is callee e.txn c.instr n a w I s.mem ∧ (∀ ca ∈ cas, ∃ i x, i < n ∧ callee.accounts[i]? = some x ∧ ca.writable = x.isWritable ∧ idxOf c.instr ca.indexInCaller = I i ∧ hd c.table c.instr ca.indexInCaller = a i ∧
        ∃ j, j < n ∧ a j = a i ∧ wd (guest s.mem) (infos + 56 * j + 16) = some (.ofNat (claimed s.mem ca))) ∧
      ∀ i, i < n → (∃ x, e.txn.accounts[I i]? = some x ∧ x.executable = true) ∨ ∃ ca ∈ cas, idxOf c.instr ca.indexInCaller = I i ∧ hd c.table c.instr ca.indexInCaller = a i := by
  have K := B.asked
  have A := K.asks
  have few := P.few
  have ev : UInt64.ofNat (s.getReg 1).toNat = UInt64.ofNat ix := by rw [UInt64.ofNat_toNat, r1]
  have ei : UInt64.ofNat (s.getReg 2).toNat = UInt64.ofNat infos := by rw [UInt64.ofNat_toNat, r2]
  have en : (s.getReg 3).toNat = n := by rw [r3, UInt64.toNat_ofNat']; omega
  have eM : UInt64.ofNat M = UInt64.ofNat metas := said P.list (ofNat_same ev 8) A.metas.2
  have cnt : ci.metas.size = n := nat_same (said P.count (ofNat_same ev 16) A.count.1) (by have := A.count.2; omega) (by omega)
  -- The key of the account in place `i` is where its pointer goes.
  have at_ : ∀ i, i < n → ∃ x y, ci.metas[i]? = some x ∧ callee.accounts[i]? = some y ∧ Has s.mem (a i + 8) x.key.bytes ∧ e.txn.keys.findIdx? (· = x.key) = some y.indexInTxn ∧ wd (guest s.mem) (M + 16 * i) = some (.ofNat (a i + 8)) ∧ (x.isWritable = true ↔ w i = true) ∧
      (y.isWritable = true ↔ ∃ (j : Nat) (z : CpiMeta), ci.metas[j]? = some z ∧ e.txn.keys.findIdx? (· = z.key) = some y.indexInTxn ∧ z.isWritable = true) := fun i hi => by
    have hx := Array.getElem?_eq_getElem (xs := ci.metas) (i := i) (by omega)
    obtain ⟨p, p1, p2, p3, v, p4, p5⟩ := A.each i _ hx
    obtain ⟨y, y1, y2, y3⟩ := K.prepared.each i _ hx
    have ep := said (P.key i hi) (ofNat_same eM _) p2
    have p2 : wd (guest s.mem) (M + 16 * i) = some (.ofNat p) := p2
    have ew := said (P.writable i hi) (ofNat_same (ofNat_same eM (16 * i)) 8) p4
    refine ⟨_, y, hx, y1, Has.at p3 ep, y2, by rw [p2, ep], ?_, y3⟩
    rw [p5, ew]
    cases w i <;> simp
  -- One key, one header.
  have one_ : ∀ i j, i < n → j < n → ∀ k : ByteArray, k.size = 32 → Has s.mem (a i + 8) k → Has s.mem (a j + 8) k → a i = a j := fun i j hi hj k sz h1 h2 => by
    refine Classical.byContradiction fun ne => ?_
    obtain ⟨_, _, -, -, -, -, w1, -⟩ := at_ i hi
    obtain ⟨_, _, -, -, -, -, w2, -⟩ := at_ j hj
    have a1 := P.place i hi; have a2 := P.place j hj
    have M64 : (UInt64.ofNat M).toNat = M := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt A.metas.1]
    obtain ⟨q, q1, q2⟩ := D (.ofNat M) (.ofNat ci.metas.size) A.metas.2 A.count.1 i j (by rw [cnt, UInt64.toNat_ofNat']; omega) (by rw [cnt, UInt64.toNat_ofNat']; omega) _ _ (by rw [M64]; exact w1) (by rw [M64]; exact w2)
      fun h => ne (by have := nat_same h (by omega) (by omega); omega)
    rw [ofNat_plus, ofNat_plus] at q2
    exact q2 ((h1 q (by omega)).2.trans (h2 q (by omega)).2.symm)
  let I : Nat → Nat := fun i => idxOf callee i
  have hI : ∀ {i : Nat} {y : InstrAccount}, callee.accounts[i]? = some y → I i = y.indexInTxn := fun h => by simp only [I, idxOf, Array.getD_eq_getD_getElem?, h, Option.getD_some]
  have sames : ∀ i j, i < n → j < n → (I i = I j ↔ a i = a j) := fun i j hi hj => by
    obtain ⟨x, y, -, y1, h1, f1, -⟩ := at_ i hi
    obtain ⟨x', y', -, y1', h1', f1', -⟩ := at_ j hj
    rw [hI y1, hI y1']
    constructor
    · intro h
      rw [h] at f1
      have ek : x.key = x'.key := Option.some.inj ((index_found f1).symm.trans (index_found f1'))
      rw [ek] at h1
      exact one_ i j hi hj _ x'.key.size_eq h1 h1'
    · intro h
      rw [h] at h1
      have ek : x.key = x'.key := key_eq (h1.unique h1' (x.key.size_eq.trans x'.key.size_eq.symm))
      rw [ek, f1'] at f1; exact (Option.some.inj f1).symm
  -- The copy that was found for an account is at its header.
  have copy_ : ∀ ca ∈ cas, ∃ i x, i < n ∧ callee.accounts[i]? = some x ∧ ca.writable = x.isWritable ∧ idxOf c.instr ca.indexInCaller = I i ∧ hd c.table c.instr ca.indexInCaller = a i ∧
      ∃ j, j < n ∧ a j = a i ∧ wd (guest s.mem) (infos + 56 * j + 16) = some (.ofNat (claimed s.mem ca)) := fun ca mem => by
    obtain ⟨i, j, _, y, _, hi, y1, -, -, kj, C⟩ := K.taken.each ca mem
    rw [K.prepared.size, cnt] at hi
    have hj : j < n := by rw [← en, ← K.count]; exact (Array.getElem?_eq_some_iff.1 kj).1
    obtain ⟨x, y', -, y1', h1, f1, -⟩ := at_ i hi
    rw [y1] at y1'; cases y1'
    obtain ⟨p, p1, p2, p3, -⟩ := K.told j _ kj
    have e1 : (((seen c s e).ctx.txn.keys[y.indexInTxn]?.map (·.bytes)).getD ByteArray.empty) = x.key.bytes := by
      show ((e.txn.keys[y.indexInTxn]?.map (·.bytes)).getD ByteArray.empty) = _
      rw [index_found f1]; rfl
    rw [e1] at p3
    have ep := said (P.info j hj) (ofNat_same ei _) p2
    have eh := said (P.info j hj) (ofNat_same ei _) C.keyAt
    have s1 := C.small; have s2 := P.place j hj
    have hh : hd c.table c.instr y.indexInCaller = a j := by have := nat_same eh (by omega) (by omega); omega
    have aa := one_ i j hi hj _ x.key.size_eq h1 (Has.at p3 ep)
    obtain ⟨-, -, ix_⟩ := K.allowed.first y (by simpa using Array.mem_of_getElem? y1)
    refine ⟨i, y, hi, y1, C.writable, by rw [C.index, hI y1]; exact ix_, by rw [C.index, hh, aa], j, hj, aa.symm, ?_⟩
    have L : wd (guest s.mem) ((s.getReg 2).toNat + 56 * j + 16) = some (.ofNat (claimed s.mem ca)) := word_le o (UInt64.toNat_lt _) (has_load o low (by have := C.low; omega) C.len)
    unfold wd at L ⊢
    rw [← ofNat_same (ofNat_same ei (56 * j)) 16]; exact L
  refine ⟨I, ⟨by rw [K.prepared.size, cnt], fun _ _ => rfl, fun i hi => ?_, sames, fun i hi => ?_⟩, copy_, fun i hi => ?_⟩
  · obtain ⟨x, y, -, y1, h1, f1, -, -, wr⟩ := at_ i hi
    refine ⟨y, y1, (hI y1).symm, wr.trans ⟨?_, ?_⟩⟩
    · rintro ⟨j, z, z1, z2, z3⟩
      have hj : j < n := by rw [← cnt]; exact (Array.getElem?_eq_some_iff.1 z1).1
      obtain ⟨x', y', x1, y2, -, f2, -, w2, -⟩ := at_ j hj
      rw [z1] at x1; cases x1
      rw [z2] at f2
      exact ⟨j, hj, w2.1 z3, (sames j i hj hi).1 (by rw [hI y2, hI y1]; exact (Option.some.inj f2).symm)⟩
    · rintro ⟨j, hj, wj, aj⟩
      obtain ⟨x', y', x1, y2, -, f2, -, w2, -⟩ := at_ j hj
      have := (sames j i hj hi).2 aj
      rw [hI y2, hI y1] at this
      exact ⟨j, x', x1, by rw [f2, this], w2.2 wj⟩
  · obtain ⟨x, y, -, y1, h1, f1, -⟩ := at_ i hi
    obtain ⟨bound, fresh, ix_⟩ := K.allowed.first y (by simpa using Array.mem_of_getElem? y1)
    exact ⟨y, x.key, y1, bound, fresh, ix_.trans (hI y1).symm, by rw [hI y1]; exact index_found f1, h1⟩
  · obtain ⟨x, y, -, y1, -⟩ := at_ i hi
    rcases K.taken.all i y (by rw [K.prepared.size, cnt]; exact hi) y1 with ⟨z, z1, z2⟩ | ⟨ca, mem, ic⟩
    · exact .inl ⟨z, by rw [hI y1]; exact z1, z2⟩
    · refine .inr ⟨ca, mem, ?_⟩
      obtain ⟨-, -, ix_⟩ := K.allowed.first y (by simpa using Array.mem_of_getElem? y1)
      have e1 : idxOf c.instr ca.indexInCaller = I i := by rw [ic, hI y1]; exact ix_
      obtain ⟨j, _, hj, -, -, e2, e3, -⟩ := copy_ ca mem
      exact ⟨e1, by rw [e3]; exact (sames j i hj hi).1 (e2.symm.trans e1)⟩

#assert_std_axioms named_
end SolanaLift.Ran
