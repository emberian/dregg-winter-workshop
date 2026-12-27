-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Invoke
import SolanaLift.Ran.Input
import Svm.Proof.EpochRewardsSysvar

/-! # Careful invocations from the vault's header layout

Use the original account headers in the serialized input. Repeated
references to a header are legal. No pairwise comparison of the bytes
at the callee's pointers is assumed. The write restriction is checked
on the caller, before the runtime resolves duplicate metas. -/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm
open SolanaLift.Vault hiding bytesAt
open Svm Svm.Sys SolanaLift.Layout SolanaLift.Refine SolanaLift.Path

set_option autoImplicit false
attribute [local irreducible] near

variable {c : Course} {s : VmState} {e : InvokeCtx}

/-- A pointer into the key bytes of a first occurrence of an account
in the input, still carrying its original transaction key. -/
def HeaderKey (c : Course) (m : Memory) (p : UInt64) : Prop :=
  ∃ j k, j < c.instr.accounts.size ∧ Layout.Fresh c.instr j ∧
    c.table.keys[idxOf c.instr j]? = some k ∧ p = .ofNat (hd c.table c.instr j + 8) ∧
    Has m (hd c.table c.instr j + 8) k.bytes

/-- The key of an account is still in its header, when the 32 bytes there are those of the input. -/
theorem header_same (o : c.Older) (l : c.Clean) {j : Nat}
    (hj : j < c.instr.accounts.size) (fj : Layout.Fresh c.instr j)
    {g : Sbpf.GuestMem} (inputOk : Holds g c.sr.buffer)
    {m : Memory} (reads : (memOf (guest m)).rd = (memOf g).rd)
    (byte : ∀ i, i < 32 → (memOf (guest m)).byte (UInt64.ofNat (hd c.table c.instr j + 8 + i)) = (memOf g).byte (UInt64.ofNat (hd c.table c.instr j + 8 + i))) :
    HeaderKey c m (.ofNat (hd c.table c.instr j + 8)) := by
  obtain ⟨pk, b⟩ := c.buffer_is o l
  obtain ⟨a, k, ha, hk, -⟩ := account_there l hj
  refine ⟨j, k, hj, fj, hk, rfl, ?_⟩
  have r := record_there (cfg := .ofFeatures c.env.features) (pk := pk) hj fj ha hk
  rw [← b.buffer] at r
  unfold fullRecord Svm.AlignedRecord.header at r
  have ks := r.inl.inl.inl.inl.inl.inl.inr
  simp only [ByteArray.size_append, SolanaLift.Refine.flag_size, show (ByteArray.mk #[0xff]).size = 1 from rfl,
    show (Svm.Bytes.zeros 4).size = 4 from rfl] at ks
  have seg : Seg c.sr.buffer (near c.table c.instr j + 8) k.bytes := ks.at (by omega)
  intro i hi
  have ⟨val, rd⟩ := inputOk (near c.table c.instr j + 8 + i) (by have := seg.fits; omega)
  change (memOf (guest m)).rd _ ∧ (memOf (guest m)).byte _ = _
  rw [reads, byte i (by rwa [Pubkey.size_eq] at hi)]
  rw [show hd c.table c.instr j + 8 + i = input + (near c.table c.instr j + 8 + i) by
    unfold hd input; omega]
  exact ⟨rd, val.trans (seg.get i hi)⟩

theorem header_of_input (o : c.Older) (l : c.Clean) {j : Nat}
    (hj : j < c.instr.accounts.size) (fj : Layout.Fresh c.instr j)
    {g : Sbpf.GuestMem} (inputOk : Holds g c.sr.buffer)
    {m : Memory} {W : List (Nat × Nat)} (frame : Keeps W g (guest m))
    (away : ∀ i, i < 32 → ¬ In W (UInt64.ofNat (hd c.table c.instr j + 8 + i)).toNat) :
    HeaderKey c m (.ofNat (hd c.table c.instr j + 8)) :=
  header_same o l hj fj inputOk frame.rd fun i hi => frame.byte _ (away i hi)

theorem header_difference (l : c.Clean) {m : Memory} {p q : UInt64}
    (a : HeaderKey c m p) (b : HeaderKey c m q) (ne : p ≠ q) :
    ∃ k, k < 32 ∧ byteOf m (p + .ofNat k) ≠ byteOf m (q + .ofNat k) := by
  obtain ⟨i, x, hi, fi, xi, rfl, hx⟩ := a
  obtain ⟨j, y, hj, fj, yj, rfl, hy⟩ := b
  apply Classical.byContradiction
  intro no
  have eq : x = y := by
    apply key_eq
    refine Cpi.ba_ext (by rw [Pubkey.size_eq, Pubkey.size_eq]) fun k hk => ?_
    rw [← (hx k hk).2, ← (hy k (by rw [Pubkey.size_eq] at *; exact hk)).2,
      ← ofNat_plus (_ + 8) k, ← ofNat_plus (_ + 8) k]
    exact Classical.byContradiction fun diff => no ⟨k, by rwa [Pubkey.size_eq] at hk, diff⟩
  subst y
  have ij := fresh_one l.named.few hi hj fi fj (l.once _ _ _ xi yj)
  exact ne (by rw [ij])

theorem distinct_of_headers (l : c.Clean) {m : Memory} {vs : List UInt64}
    {ix infos metas n : Nat} {a : Nat → Nat} {w : Nat → Bool}
    (arg : (vs.getD 0 0).toNat = ix)
    (pt : Points (guest m) ix infos metas n a w)
    (keys : ∀ i, i < n → HeaderKey c m (.ofNat (a i + 8))) :
    Distinct vs (guest m) := by
  intro M N hm hn i j hi hj p q hp hq ne
  rw [arg] at hm hn
  have em := pt.list M hm
  have en := pt.count N hn
  rw [en, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := pt.few; omega)] at hi hj
  have off : UInt64.ofNat M.toNat = UInt64.ofNat metas := by rw [UInt64.ofNat_toNat, em]
  have ep := said (pt.key i hi) (ofNat_same off _) hp
  have eq := said (pt.key j hj) (ofNat_same off _) hq
  subst p q
  exact header_difference l (keys i hi) (keys j hj) ne

/-- The vault's layouts for a call. The length word is one of the
System or token instruction lengths. -/
def LaidCall (c : Course) (s : VmState) : Prop :=
  ∃ infos metas n a w, ∃ len : UInt64,
    Points (guest s.mem) ((argsOf s 5).getD 0 0).toNat infos metas n a w ∧
    (∀ i, i < n → HeaderKey c s.mem (.ofNat (a i + 8))) ∧
    Says (guest s.mem) .b8 (((argsOf s 5).getD 0 0).toNat + 32) len ∧ len ≠ 0

theorem laid_transfer {infos metas data a b : Nat}
    (t : ToSystem (guest s.mem) ((argsOf s 5).getD 0 0).toNat metas data 2 12)
    (x : Named (guest s.mem) metas infos 0 a 1) (y : Named (guest s.mem) metas infos 1 b 0)
    (ha : HeaderKey c s.mem (.ofNat (a + 8))) (hb : HeaderKey c s.mem (.ofNat (b + 8))) :
    LaidCall c s := by
  refine ⟨_, _, _, _, _, _, points_two t x y, ?_, t.len, by decide⟩
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact ha
  · exact hb

theorem laid_single {infos metas data a : Nat} {len : UInt64}
    (t : ToSystem (guest s.mem) ((argsOf s 5).getD 0 0).toNat metas data 1 len)
    (x : Named (guest s.mem) metas infos 0 a 1) (len_ok : len = 36 ∨ len = 52)
    (ha : HeaderKey c s.mem (.ofNat (a + 8))) : LaidCall c s :=
  ⟨_, _, _, _, _, _, points_one t x, fun _ _ => ha, t.len, by
    rcases len_ok with rfl | rfl <;> decide⟩

theorem laid_create {infos metas data a b : Nat}
    (t : ToSystem (guest s.mem) ((argsOf s 5).getD 0 0).toNat metas data 2 52)
    (x : Named (guest s.mem) metas infos 0 a 1) (y : Named (guest s.mem) metas infos 1 b 1)
    (ha : HeaderKey c s.mem (.ofNat (a + 8))) (hb : HeaderKey c s.mem (.ofNat (b + 8))) :
    LaidCall c s := by
  refine ⟨_, _, _, _, _, _, points_two t x y, ?_, t.len, by decide⟩
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact ha
  · exact hb

theorem laid_token {infos metas n : Nat} {a L : Nat → Nat} {w : Nat → Bool} {len : UInt64}
    (list : Says (guest s.mem) .b8 (((argsOf s 5).getD 0 0).toNat + 8) (.ofNat metas))
    (count : Says (guest s.mem) .b8 (((argsOf s 5).getD 0 0).toNat + 16) (.ofNat n))
    (length : Says (guest s.mem) .b8 (((argsOf s 5).getD 0 0).toNat + 32) len)
    (nonempty : 0 < len.toNat) (few : n < 2^63)
    (accts : ∀ i, i < n → Listed (guest s.mem) metas infos i (a i) (w i) (L i))
    (keys : ∀ i, i < n → HeaderKey c s.mem (.ofNat (a i + 8))) : LaidCall c s := by
  refine ⟨infos, metas, n, a, w, len, ⟨list, count, few, fun i h => (accts i h).place.2,
    fun i h => (accts i h).key, fun i h => (accts i h).writable, fun i h => (accts i h).info.1⟩,
    keys, length, ?_⟩
  intro z; rw [z] at nonempty; cases nonempty

theorem decoded_hash (decoded : ∀ r, c.env.sysvars.epochRewards = some r →
    ∃ b, EpochRewardsSysvar.decode b = some r) : c.Hashed := by
  intro r h
  obtain ⟨b, hb⟩ := decoded r h
  rw [EpochRewardsSysvar.decode_layout] at hb
  split at hb
  · rename_i ok
    cases hb
    simp at ok
    simp [ByteArray.size_extract]; omega
  · cases hb

open Cpi (exec) in
/-- Any successful C invocation has a resolved callee, including the
transaction after account pull and the exact compute budget handed
to it. No placement or reachability hypotheses are needed here. -/
theorem asks_of_handler {s' : VmState} {e' : InvokeCtx}
    (h : c.handler sysInvoke s e = ⟨.ok (), s', e'⟩) :
    ∃ i U u, c.Asks s e i U u := by
  have run : ∃ mc, exec (Sys.invokeSigned .c (executeInstrN c.n c.env)
      (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat
      (s.getReg 4).toNat (s.getReg 5).toNat)
      { vm := s, ctx := e, memCfg := c.rp.program.memCfg } =
        (.ok (), { vm := s', ctx := e', memCfg := mc }) := by
    unfold Course.handler syscallHandler at h
    have k : syscallByKey c.env.features false (UInt32.ofNat sysInvoke.toNat) = some "sol_invoke_signed_c" :=
      Cpi.key_invoke_c _
    rw [k] at h
    dsimp only at h
    rw [show Sys.byName? (executeInstrN c.n c.env) "sol_invoke_signed_c" =
      some (Sys.invokeSigned .c (executeInstrN c.n c.env)) from rfl] at h
    dsimp only at h
    unfold Sys.invoke at h
    dsimp only at h
    rcases hr : (Sys.invokeSigned .c (executeInstrN c.n c.env)
      (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat
      (s.getReg 4).toNat (s.getReg 5).toNat).run.run
      { vm := s, ctx := e, memCfg := c.rp.program.memCfg } with ⟨x, t⟩
    rw [hr] at h
    cases x with
    | error x => cases h
    | ok x => cases h; exact ⟨t.memCfg, hr⟩
  obtain ⟨mc, run⟩ := run
  rw [Cpi.invokeSigned_run] at run
  dsimp only at run
  rcases hx : exec (Sys.invokeSignedCore .c (executeInstrN c.n c.env)
      (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat
      (s.getReg 4).toNat (s.getReg 5).toNat)
      (pulled { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) with ⟨rr, x⟩
  dsimp only [pulled] at hx
  rw [hx] at run
  obtain ⟨⟩ | ⟨⟨⟩⟩ := rr
  · rename_i h; cases h <;> cases run
  rw [Layout.core_eq, Layout.asked_leads] at hx
  obtain ⟨⟨callee, cas⟩, t₂, h1, h2⟩ := Cpi.Kept.ok_bind hx
  dsimp only at h2
  rw [second_eq] at h2
  obtain ⟨fl, t₃, h5, -⟩ := Cpi.Kept.ok_bind h2
  exact ⟨callee, traced t₃.ctx.txn callee, t₃.vm.cu, cas, t₂, fl, t₃, h1, h5, rfl, rfl⟩

theorem same_callee {i j : InstrInfo} {u v : Nat} {U V : TxnCtx}
    (x : c.Asks s e i U u) (y : c.Asks s e j V v) : i = j := by
  obtain ⟨_, _, _, _, h, _⟩ := x
  obtain ⟨_, _, _, _, g, _⟩ := y
  rw [g] at h
  cases h
  rfl

/-- Only the caller's writable accounts need to be data accounts. -/
theorem careful_of_headers (o : c.Older) (l : c.Clean) (decoded : ∀ r, c.env.sysvars.epochRewards = some r →
      ∃ b, EpochRewardsSysvar.decode b = some r)
    (layout : ∀ s e, c.Comes sysInvoke s e → LaidCall c s)
    (data : ∀ s e, c.Comes sysInvoke s e → ∀ j, j < c.instr.accounts.size →
      TxnCtx.isWritableIdx c.instr j = true →
      ∀ x, e.txn.accounts[idxOf c.instr j]? = some x → x.executable = false) :
    c.Careful := by
  have hash := decoded_hash decoded
  refine ⟨?_, ?_, ?_, hash⟩
  · intro s e _ _ cm _
    obtain ⟨_, _, _, _, _, _, pt, keys, _⟩ := layout s e cm
    exact distinct_of_headers l rfl pt keys
  · intro s e _ _ cm _ v hv
    obtain ⟨_, _, _, _, _, _, _, _, len, nz⟩ := layout s e cm
    exact fun zero => nz ((len v hv).symm.trans zero)
  · intro s e s' e' callee U u cm went ask a ha wa x hx
    obtain ⟨_, _, _, _, _, _, _, _, back⟩ := came_back o l (at_call o l hash cm) went
    obtain rfl := same_callee ask back.asks
    have mem : a ∈ callee.accounts.toList := by simpa using ha
    obtain ⟨lt, _, idx⟩ := back.asked.allowed.first a mem
    exact data s e cm _ lt (back.asked.allowed.writes a mem wa) x (by rw [idx]; exact hx)

#assert_std_axioms asks_of_handler same_callee
#assert_std_axioms header_same header_of_input laid_create laid_token decoded_hash
#assert_std_axioms header_difference distinct_of_headers laid_transfer laid_single careful_of_headers
end SolanaLift.Ran
