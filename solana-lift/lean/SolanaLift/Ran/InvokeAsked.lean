-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvokeLooks

/-!
# What is invoked, and where the caller has the accounts

`asked_gives`: when the first half of `sol_invoke_signed_c` goes through, it has read an instruction where the first argument points, built the callee from it by the rules of privilege, and found for each account that the callee names, once
each and but for programs, the caller's own copy (`Copy_`): the pointers that the caller gave for it are those of the header that the loader wrote.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm
open SolanaLift.Vault hiding bytesAt
open Svm Svm.Sys SolanaLift.Layout SolanaLift.Refine SolanaLift.Path
open Cpi (exec Shape)

set_option autoImplicit false
attribute [local irreducible] near

/-- Where the header of the account in place `j` begins. -/
def hd (T₀ : TxnCtx) (instr : InstrInfo) (j : Nat) : Nat := 0x400000000 + near T₀ instr j

/-- **The caller's copy of an account**: `h` is where its header is, `orig` how long the account was when the caller began, `j` which of the caller's descriptions at `infos` is of it, `n` the length that the caller says. -/
structure Copy_ (m : Memory) (c : MemCfg) (infos h orig ic j : Nat) (w : Bool) (n : Nat) (ca : CallerAccount) : Prop where
  index : ca.indexInCaller = ic
  writable : ca.writable = w
  first : ca.origDataLen = orig
  addr : ca.vmDataAddr = h + 88
  small : h + 88 < 2 ^ 64
  keyAt : wd (guest m) (infos + 56 * j) = some (.ofNat (h + 8))
  dataAt : wd (guest m) (infos + 56 * j + 24) = some (.ofNat (h + 88))
  lam : m.translate c (.ofNat (h + 72)) 8 true = some ca.lamports
  own : m.translate c (.ofNat (h + 40)) 32 true = some ca.owner
  low : infos + 56 * j + 16 < 0x400000000
  len : m.translate c (.ofNat (infos + 56 * j + 16)) 8 true = some ca.len
  says : (m.load ca.len 8).toNat = n
  short : n ≤ orig + 10240
  data : (n = 0 ∧ ca.data = none) ∨ (0 < n ∧ ∃ l, ca.data = some l ∧ m.translate c (.ofNat (h + 88)) n true = some l)
  size : ca.serializedLen = n

/-- The word at a place is what a load of it gives. -/
theorem has_load {m : Memory} {c : MemCfg} (o : One m) (L : Lower c) {a : Nat} {w : Bool} {q : Loc} (ha : a < 2 ^ 64) (h : m.translate c (.ofNat a) 8 w = some q) : Has m a (Bytes.le 8 (m.load q 8).toNat) := by
  obtain ⟨k, -⟩ := has_read o L ha h (by decide)
  have f := (translate_there o L h (by decide)).2.2.1
  have e : (m.load q 8).toNat = loadLE (m.bytes q.region) q.off 8 := loadLE64_toNat _ _ _ (Nat.le_refl _)
  rw [e, Bytes.le_loadLE _ _ _ f]; exact k

section
variable {T₀ : TxnCtx} {instr : InstrInfo} {s : SysState}

/-- What the caller's context says of where the accounts are. -/
structure Placed_ (T₀ : TxnCtx) (instr : InstrInfo) (s : SysState) : Prop where
  ix : s.ctx.instr = instr
  dep : s.ctx.isDeprecated = false
  older : s.ctx.features.active .virtual_address_space_adjustments = false
  notes : ∀ j, j < instr.accounts.size → Fresh instr j → s.ctx.accMetas[j]?.getD {} = Layout.noted T₀ instr j none
  inside : ∀ j, j < instr.accounts.size → Fresh instr j → near T₀ instr j + 88 + (acctOf T₀ instr j).data.size + 10240 ≤ 2 ^ 32
  few : ∀ j, j < instr.accounts.size → idxOf instr j < 256

theorem caller_gives (P : Placed_ T₀ instr s) (o : One s.vm.mem) (L : Lower s.memCfg) {infos cnt : Nat} {raw : ByteArray} (hr : Has s.vm.mem infos raw) (sz : raw.size = cnt * 56) {j ic : Nat} (hj : j < cnt) (hi : ic < instr.accounts.size) (fi : Fresh instr ic) (w : Bool) :
    Gives s (Sys.translateCallerAccount .c infos raw j ic w) fun ca => ∃ n, Copy_ s.vm.mem s.memCfg infos (hd T₀ instr ic) (acctOf T₀ instr ic).data.size ic j w n ca := by
  unfold Sys.translateCallerAccount
  refine .bind .getCtx fun x hx => ?_
  have fit : j * 56 + 56 ≤ raw.size := by omega
  have ins : hd T₀ instr ic + 88 < 2 ^ 64 := by have := P.inside ic hi fi; unfold hd; omega
  have hm : x.accMetas[ic]?.getD {} = Layout.noted T₀ instr ic none := by rw [hx]; exact P.notes ic hi fi
  have dep : x.isDeprecated = false := by rw [hx]; exact P.dep
  have old : x.features.active .virtual_address_space_adjustments = false := by rw [hx]; exact P.older
  have hinfo : CpiAbi.cInfoCodec.readAt (CpiAbi.infoSize .c) raw (j * CpiAbi.infoSize .c) = _ := info_read fit
  clear hx
  generalize x.accMetas[ic]?.getD {} = M at hm
  refine .ite (fun _ => .fail_bind _ _) fun k1 => .ite (fun _ => .fail_bind _ _) fun k2 => .bind (R := fun la => la = (CpiAbi.cInfoCodec.readAt (CpiAbi.infoSize .c) raw (j * CpiAbi.infoSize .c)).lamportsAddr) (.pure rfl) fun la hla =>
    .ite (fun _ => .fail_bind _ _) fun k3 => .bind (.st L.vas _ _ _) fun lam h1 => .bind (.st L.vas _ _ _) fun own h2 => ?_
  refine .bind (R := fun p => p = ((CpiAbi.cInfoCodec.readAt (CpiAbi.infoSize .c) raw (j * CpiAbi.infoSize .c)).dataAddr, infos + j * CpiAbi.infoSize .c + CpiAbi.cDataLenOff)) (.pure rfl) fun p hp =>
    .ite (fun _ => .fail_bind _ _) fun k4 => .ite (fun _ => .fail_bind _ _) fun k5 => .bind (.st L.vas _ _ _) fun ln h3 => .bind (.loadU64 _) fun n hn => .ite (fun _ => .fail_bind _ _) fun k6 => ?_
  refine .ite (fun h => by simp [old] at h) fun _ => .ite (fun h => by simp [old] at h) fun _ => .bind (.sliceSt L.vas _ _ _) fun d h4 => .bind (R := fun q => q = (d, n)) (.pure rfl) fun q hq => .bind (.charge _) fun _ _ => .pure ⟨n, ?_⟩
  subst hq hla hp
  have k1 : (CpiAbi.cInfoCodec.readAt (CpiAbi.infoSize .c) raw (j * CpiAbi.infoSize .c)).keyAddr = M.vmKeyAddr := Decidable.not_not.1 k1
  have k2 : (CpiAbi.cInfoCodec.readAt (CpiAbi.infoSize .c) raw (j * CpiAbi.infoSize .c)).ownerAddr = M.vmOwnerAddr := Decidable.not_not.1 k2
  have k3 : (CpiAbi.cInfoCodec.readAt (CpiAbi.infoSize .c) raw (j * CpiAbi.infoSize .c)).lamportsAddr = M.vmLamportsAddr := Decidable.not_not.1 k3
  have k4 : (CpiAbi.cInfoCodec.readAt (CpiAbi.infoSize .c) raw (j * CpiAbi.infoSize .c)).dataAddr = M.vmDataAddr := Decidable.not_not.1 k4
  have k5 : infos + j * 56 + 16 < 0x400000000 := Nat.lt_of_not_ge k5
  have k6 : n ≤ reservedFor x.isDeprecated M.originalDataLen := Nat.le_of_not_gt k6
  have h2 : s.vm.mem.translate s.memCfg (UInt64.ofNat (CpiAbi.cInfoCodec.readAt (CpiAbi.infoSize .c) raw (j * CpiAbi.infoSize .c)).ownerAddr) 32 true = some own := h2
  have h3 : s.vm.mem.translate s.memCfg (UInt64.ofNat (infos + j * 56 + 16)) 8 true = some ln := h3
  dsimp only at h4
  rw [k3] at h1; rw [k2] at h2; rw [k4] at h4
  rw [hm] at k1 k4 k6 h1 h2 h4
  rw [hinfo] at k1 k4
  rw [dep] at k6
  have k1 : loadLE raw (j * 56) 8 = hd T₀ instr ic + 8 := k1
  have k4 : loadLE raw (j * 56 + 24) 8 = hd T₀ instr ic + 88 := k4
  have w0 := hr.word o (k := j * 56) (by omega)
  have w1 := hr.word o (k := j * 56 + 24) (by omega)
  rw [k1] at w0; rw [k4] at w1
  have e : j * 56 = 56 * j := Nat.mul_comm _ _
  rw [e] at w0 w1 h3 k5
  exact ⟨rfl, rfl, by rw [hm]; rfl, by show (CpiAbi.cInfoCodec.readAt (CpiAbi.infoSize .c) raw (j * CpiAbi.infoSize .c)).dataAddr = _; rw [hinfo]; exact k4, ins, w0, by rw [Nat.add_assoc]; exact w1, h1, h2, k5, h3, hn.symm, k6, h4, rfl⟩

/-- The callee's accounts among the first `i`: each has a copy, once, but for programs. -/
structure Taken (T₀ : TxnCtx) (instr : InstrInfo) (s : SysState) (infos : Nat) (keys : Array ByteArray) (callee : InstrInfo) (i : Nat) (cas : Array CallerAccount) : Prop where
  each : ∀ ca ∈ cas, ∃ (k j n : Nat) (a : InstrAccount) (x : Account), k < i ∧ callee.accounts[k]? = some a ∧ s.ctx.txn.accounts[a.indexInTxn]? = some x ∧ x.executable = false ∧
    keys[j]? = some ((s.ctx.txn.keys[a.indexInTxn]?.map (·.bytes)).getD ByteArray.empty) ∧ Copy_ s.vm.mem s.memCfg infos (hd T₀ instr a.indexInCaller) (acctOf T₀ instr a.indexInCaller).data.size a.indexInCaller j a.isWritable n ca
  all : ∀ (k : Nat) (a : InstrAccount), k < i → callee.accounts[k]? = some a → (∃ x, s.ctx.txn.accounts[a.indexInTxn]? = some x ∧ x.executable = true) ∨ ∃ ca ∈ cas, ca.indexInCaller = a.indexInCaller
  once : (cas.toList.map (·.indexInCaller)).Nodup

theorem accounts_gives (P : Placed_ T₀ instr s) (o : One s.vm.mem) (L : Lower s.memCfg) {infos cnt : Nat} {raw : ByteArray} (hr : Has s.vm.mem infos raw) (sz : raw.size = cnt * 56) {keys : Array ByteArray} (hk : keys.size = cnt) {callee : InstrInfo}
    (al : Allowed s.ctx.txn instr callee) (same : ∀ a ∈ callee.accounts.toList, ∀ b ∈ callee.accounts.toList, a.indexInTxn = b.indexInTxn → a.indexInCaller = b.indexInCaller) :
    Gives s (Sys.translateAccounts .c infos raw keys callee) (Taken T₀ instr s infos keys callee callee.accounts.size) := by
  unfold Sys.translateAccounts
  refine .bind (R := Taken T₀ instr s infos keys callee callee.accounts.size) (.forIn'_range (Taken T₀ instr s infos keys callee) (fun i m cas hi C => ?_)
    ⟨fun _ h => by simp at h, fun _ _ h => absurd h (Nat.not_lt_zero _), by simp⟩) fun _ h => .pure h
  have hgi : callee.accounts[i]? = some callee.accounts[i] := Array.getElem?_eq_getElem hi
  have mem : callee.accounts[i] ∈ callee.accounts.toList := by simp
  have mem_ : ∀ {k : Nat} {b : InstrAccount}, callee.accounts[k]? = some b → b ∈ callee.accounts.toList := fun h => by simpa using Array.mem_of_getElem? h
  dsimp only
  generalize callee.accounts[i] = a at *
  have old : ∀ ca ∈ cas, ∃ (k j n : Nat) (a : InstrAccount) (x : Account), k < i + 1 ∧ callee.accounts[k]? = some a ∧ s.ctx.txn.accounts[a.indexInTxn]? = some x ∧ x.executable = false ∧
    keys[j]? = some ((s.ctx.txn.keys[a.indexInTxn]?.map (·.bytes)).getD ByteArray.empty) ∧ Copy_ s.vm.mem s.memCfg infos (hd T₀ instr a.indexInCaller) (acctOf T₀ instr a.indexInCaller).data.size a.indexInCaller j a.isWritable n ca := fun ca h => by
      obtain ⟨k, j, n, a, x, h1, h2⟩ := C.each ca h; exact ⟨k, j, n, a, x, by omega, h2⟩
  refine .ite (fun seen => .pure ⟨_, rfl, old, fun k b hk hb => ?_, C.once⟩) fun fresh => ?_
  · by_cases e : k = i
    · subst e
      rw [hgi] at hb; cases hb
      cases hf : callee.accounts.findIdx? (fun x => x.indexInTxn == a.indexInTxn) with
      | none => rw [Array.findIdx?_eq_none_iff] at hf; have := hf a (by simpa using mem); simp at this
      | some z =>
        obtain ⟨hz, hq, hmin⟩ := Array.findIdx?_eq_some_iff_getElem.1 hf
        simp only [beq_iff_eq] at hq
        have hgz := Array.getElem?_eq_getElem hz
        have lt : z < k := by
          rcases Nat.lt_trichotomy z k with h | h | h
          · exact h
          · subst h; exact (seen hf).elim
          · have := hmin k h; rw [Array.getElem?_eq_getElem hi] at hgi; cases hgi; simp at this
        have k2 := C.all z _ lt hgz
        rw [hq, same _ (mem_ hgz) _ mem hq] at k2; exact k2
    · exact C.all k b (by omega) hb
  have fresh := Decidable.not_not.1 fresh
  refine .bind .getCtx fun x hx => ?_
  subst hx
  obtain ⟨cj, cf, ci⟩ := al.first a mem
  cases hx : s.ctx.txn.accounts[a.indexInTxn]? with
  | none => exact .fail _
  | some x =>
    dsimp only
    refine .ite (fun prog => .bind (.charge _) fun _ _ => .pure ⟨_, rfl, old, fun k b hk hb => ?_, C.once⟩) fun np => ?_
    · by_cases e : k = i
      · subst e; rw [hgi] at hb; cases hb; exact .inl ⟨x, hx, prog⟩
      · exact C.all k b (by omega) hb
    cases hkk : keys.findIdx? (fun x => decide (x = (s.ctx.txn.keys[a.indexInTxn]?.map (·.bytes)).getD ByteArray.empty)) with
    | none => exact .fail _
    | some j =>
      obtain ⟨hk1, hk2, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hkk
      simp only [decide_eq_true_eq] at hk2
      dsimp only
      refine .bind (caller_gives P o L hr sz (by omega) cj cf a.isWritable) fun ca ⟨n, cp⟩ => .pure ⟨_, rfl, fun c hc => ?_, fun k b hk hb => ?_, ?_⟩
      · rcases Array.mem_push.1 hc with hc | rfl
        · exact old c hc
        · exact ⟨i, j, n, a, x, by omega, hgi, hx, by simpa using np, by rw [Array.getElem?_eq_getElem hk1, hk2], cp⟩
      · by_cases e : k = i
        · subst e; rw [hgi] at hb; cases hb; exact .inr ⟨ca, Array.mem_push_self, cp.index⟩
        · rcases C.all k b (by omega) hb with h | ⟨c, h, e⟩
          · exact .inl h
          · exact .inr ⟨c, Array.mem_push_of_mem _ h, e⟩
      · rw [Array.toList_push, List.map_append, List.nodup_append]
        refine ⟨C.once, by simp, fun p hp q hq e => ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq
        subst hq; subst e
        obtain ⟨c, hc, he⟩ := List.mem_map.1 hp
        obtain ⟨k, _, _, b, _, h1, h2, -, -, -, cb⟩ := C.each c (by simpa using hc)
        obtain ⟨-, -, cb'⟩ := al.first b (mem_ h2)
        have : b.indexInTxn = a.indexInTxn := by rw [← cb', ← ci, ← cb.index, he, cp.index]
        have hf := (Array.findIdx?_eq_some_iff_getElem.1 fresh).2.2 k h1
        have hks : k < callee.accounts.size := (Array.getElem?_eq_some_iff.1 h2).1
        rw [Array.getElem?_eq_getElem hks] at h2; cases h2
        simp [this] at hf
end

/-! ## The callee -/

theorem mapM_each {α β ε : Type} (f : α → Except ε β) : ∀ (l : List α) (l' : List β), l.mapM f = .ok l' → l'.length = l.length ∧ ∀ (i : Nat) (x : α), l[i]? = some x → ∃ y, l'[i]? = some y ∧ f x = .ok y
  | [], l', h => by simp [List.mapM_nil, pure, Except.pure] at h; subst h; simp
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | error e => simp [hfa, bind, Except.bind] at h
    | ok b =>
      cases hr : l.mapM f with
      | error e => simp [hfa, hr, bind, Except.bind] at h
      | ok bs =>
        simp [hfa, hr, bind, Except.bind, pure, Except.pure] at h
        subst h
        obtain ⟨h1, h2⟩ := mapM_each f l bs hr
        refine ⟨by simp [h1], fun i x hx => ?_⟩
        cases i with
        | zero => cases hx; exact ⟨b, rfl, hfa⟩
        | succ i => exact h2 i x hx

/-- **The callee's instruction** has the accounts that were asked for, by their places in the transaction, in the same order; one may be written if any mention of it says so. -/
structure Prepared (T : TxnCtx) (ci : CpiInstr) (callee : InstrInfo) : Prop where
  size : callee.accounts.size = ci.metas.size
  data : callee.data = ci.data
  prog : T.keys.findIdx? (· = ci.programId) = some callee.programIdx
  each : ∀ (i : Nat) (x : CpiMeta), ci.metas[i]? = some x → ∃ a, callee.accounts[i]? = some a ∧ T.keys.findIdx? (· = x.key) = some a.indexInTxn ∧
    (a.isWritable = true ↔ ∃ (j : Nat) (y : CpiMeta), ci.metas[j]? = some y ∧ T.keys.findIdx? (· = y.key) = some a.indexInTxn ∧ y.isWritable = true)

theorem prepared {T : TxnCtx} {instr callee : InstrInfo} {ci : CpiInstr} {signers : Array ByteArray} (h : prepareInstruction T instr ci signers = .ok callee) : Prepared T ci callee := by
  unfold prepareInstruction at h
  simp only [Bind.bind, Except.bind] at h
  split at h
  · simp at h
  rename_i idxs hidx
  split at h
  case h_2 => simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i pi hpi
  split at h
  · simp at h
  rename_i accounts hacc
  split at h
  · simp at h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨n1, e1⟩ := mapM_each _ _ _ hidx
  obtain ⟨n2, e2⟩ := mapM_each _ _ _ hacc
  have ix : ∀ (i : Nat) (x : CpiMeta), ci.metas[i]? = some x → ∃ k, idxs[i]? = some k ∧ T.keys.findIdx? (· = x.key) = some k := fun i x hx => by
    obtain ⟨k, h1, h2⟩ := e1 i x (by simpa using hx)
    split at h2
    · simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2; exact ⟨_, h1, ‹_›⟩
    · cases h2
  refine ⟨by simpa [n1] using n2, rfl, hpi, fun i x hx => ?_⟩
  obtain ⟨k, h1, h2⟩ := ix i x hx
  obtain ⟨a, h3, h4⟩ := e2 i k h1
  split at h4
  · simp at h4
  simp only [pure, Except.pure, Except.ok.injEq] at h4
  subst h4
  refine ⟨_, by simpa using h3, h2, ?_⟩
  dsimp only
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨y, k'⟩, m, w⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at w
    obtain ⟨rfl, w⟩ := w
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 m
    rw [List.getElem?_zip_eq_some] at hj
    have hy : ci.metas[j]? = some y := by simpa using hj.1
    obtain ⟨k2, g1, g2⟩ := ix j y hy
    rw [hj.2] at g1; cases g1
    exact ⟨j, y, hy, g2, w⟩
  · rintro ⟨j, y, hy, g, w⟩
    obtain ⟨k2, g1, g2⟩ := ix j y hy
    rw [g] at g2; cases g2
    exact ⟨(y, k), List.mem_iff_getElem?.2 ⟨j, by rw [List.getElem?_zip_eq_some]; exact ⟨by simpa using hy, g1⟩⟩, by simp [w]⟩

/-- **What the first half found.** -/
structure Asked_ (T₀ : TxnCtx) (instr : InstrInfo) (s : SysState) (va infos cnt : Nat) (ci : CpiInstr) (M : Nat) (keys : Array ByteArray) (callee : InstrInfo) (cas : Array CallerAccount) : Prop where
  asks : AskedFor s.vm.mem va ci M
  prepared : Prepared s.ctx.txn ci callee
  allowed : Allowed s.ctx.txn instr callee
  low : infos + 56 * cnt ≤ 0x400000000
  count : keys.size = cnt
  told : ∀ (j : Nat) (k : ByteArray), keys[j]? = some k → ∃ P, P < 2 ^ 64 ∧ wd (guest s.vm.mem) (infos + 56 * j) = some (.ofNat P) ∧ Has s.vm.mem P k ∧ k.size = 32
  lens : ∀ j, j < cnt → ∃ v, wd (guest s.vm.mem) (infos + 56 * j + 16) = some v
  taken : Taken T₀ instr s infos keys callee callee.accounts.size cas

theorem asked_gives {T₀ : TxnCtx} {instr : InstrInfo} {s : SysState} (P : Placed_ T₀ instr s) (o : One s.vm.mem) (L : Lower s.memCfg) {va infos cnt sv sc : Nat} (hv : va < 2 ^ 64) (hi : infos < 2 ^ 64) :
    Gives s (Layout.asked va infos cnt sv sc) fun x => ∃ ci M keys, Asked_ T₀ instr s va infos cnt ci M keys x.1 x.2 := by
  unfold Layout.asked askedK
  refine .bind (.charge _) fun _ _ => .bind (instruction_gives o L hv) fun ci ⟨M, A⟩ => .bind .getCtx fun x hx => ?_
  subst hx
  cases s.ctx.txn.programKey? s.ctx.instr with
  | none => exact .fail _
  | some p =>
  refine .bind (.quiet (Quiet.translateSigners _ _ _)) fun si _ => .ite (fun _ => .fail_bind _ _) fun _ => ?_
  cases hp : prepareInstruction s.ctx.txn s.ctx.instr ci si with
  | error e => exact .fail_bind _ _
  | ok callee =>
  have np := prepareInstruction_no_escalation hp
  rw [P.ix] at hp np
  have al := allowed P.few hp
  refine .bind (R := fun c => c = callee) (.pure rfl) fun c hc => ?_
  subst hc
  refine .ite (fun _ => .fail_bind _ _) fun lo => ?_
  have lo : infos + satMul cnt (CpiAbi.infoSize .c) < 0x400000000 ∧ satMul cnt (CpiAbi.infoSize .c) = cnt * 56 := by
    have x : min (infos + min (cnt * 56) (2 ^ 64 - 1)) (2 ^ 64 - 1) < 17179869184 := Nat.lt_of_not_ge lo
    show infos + min (cnt * 56) (2 ^ 64 - 1) < 17179869184 ∧ min (cnt * 56) (2 ^ 64 - 1) = cnt * 56
    omega
  obtain ⟨lo, l2⟩ := lo
  refine .bind (.sliceLd _ _ _) fun l ⟨_, h1⟩ => .ite (fun _ => .fail_bind _ _) fun _ => .bind (.charge _) fun _ _ => .bind (.read_slice o L hi h1) fun raw ⟨hr, sz⟩ => ?_
  rw [l2] at lo
  have sz : raw.size = cnt * 56 := sz.trans l2
  refine .bind (.forIn_range (fun i (ks : Array ByteArray) => ks.size = i ∧ ∀ (j : Nat) (k : ByteArray), ks[j]? = some k → ∃ P, P < 2 ^ 64 ∧ wd (guest s.vm.mem) (infos + 56 * j) = some (.ofNat P) ∧ Has s.vm.mem P k ∧ k.size = 32) (fun i ks hi' ⟨n, each⟩ => ?_)
    ⟨rfl, fun j k h => by simp at h⟩) fun ks ⟨n, each⟩ => ?_
  · have fit : i * 56 + 8 ≤ raw.size := by omega
    show Gives s (Sys.ld (Bincode.Codec.u64.readAt 8 raw (i * 56)) 1 32 >>= fun l => Sys.readBytes l 32 >>= fun b => Pure.pure (ForInStep.yield (ks.push b))) _
    rw [u64_read fit, ← bind_assoc]
    refine .bind (.read o L _ 1 32 (loadLE8_lt _ _) (by decide)) fun b ⟨hb, sb⟩ => .pure ⟨_, rfl, by simp [n], fun j k h => ?_⟩
    rw [Array.getElem?_push] at h
    split at h
    · rename_i e
      obtain rfl := Option.some.inj h
      rw [n] at e; subst e
      exact ⟨_, loadLE8_lt _ _, by rw [Nat.mul_comm]; exact hr.word o fit, hb, sb⟩
    · exact each j k h
  · refine .bind (accounts_gives P o L hr sz n al fun a ha b hb e => ?_) fun cas C => .pure ⟨ci, M, ks, A, prepared hp, al, by omega, n, each, fun j hj => ⟨_, by rw [Nat.mul_comm, Nat.add_assoc]; exact hr.word o (by omega)⟩, C⟩
    have h1 := (np a ha).1; have h2 := (np b hb).1
    rw [e] at h1; rw [h1] at h2; exact Option.some.inj h2

#assert_std_axioms asked_gives
end SolanaLift.Ran
