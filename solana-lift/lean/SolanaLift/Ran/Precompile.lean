-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Lives
import SolanaLift.Ran.ReadonlyKept
import SolanaLift.Vault.StakersCertify

/-!
# The Ed25519 signatures that a program reads from the instructions sysvar were verified

When a transaction goes through (`Svm.runInstructions ... = .ok ()`) with enough fuel for all its instructions:

* `ed25519_ran`: any instruction of the Ed25519 precompile ran `Svm.Precompile.ed25519` to `.ok ()` in a context with the
  transaction's keys and top-level instruction data; so every signature record in its count verified under
  `Svm.Crypto.Ed25519.verify`, and every self-contained record (`0xFFFF`) lies inside its data and verifies on those slices.
* `certified_was_signed`: the instructions sysvar keeps its serialized prefix (all bytes before the trailing 2-byte current
  instruction index) wherever it is read-only across the transaction and every invoked instruction; so any `Course` in the
  transaction whose memory holds a `Vault.Stakers.Certificate` has a verified Ed25519 signature for each of its `N` stakers
  over the 120-byte certified statement.

`sysvarFit` bounds the whole record of the instructions at 65,536 bytes. The runtime refuses less: a transaction in which an instruction *begins* past a
16-bit offset (`Svm.Txn.instructionsSysvarOverflows`). One whose last instruction begins before that and ends after is not covered here.
-/

namespace SolanaLift.Ran
open SolanaLift.Layout
set_option autoImplicit false

/-! ## Every `Course` in `LogAll` inherits `KeptAt` -/

open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Path SolanaLift.Refine
open PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault hiding bytesAt
open SolanaLift.Vault.Kit SolanaLift.Vault.Crossing
open SolanaLift.Vault.Stakers (Ed25519At SignedBy Certificate entryWord finalLen opCertify vault_certifies)

section
variable {I : Svm.Pubkey} {Ours : Svm.Pubkey → Prop} {K : Array Svm.Pubkey} {D : Array ByteArray} {G : Nat → Prop} {sys : Svm.Account} {env : Svm.ExecEnv}

theorem logRun_kept {n : Nat}
    (ih : ∀ U instr cu l, ReadonlyG G instr → KeptAt K D G sys U → Log I Ours env n U instr cu l → ∀ c ∈ l, KeptAt K D G sys c.table ∧ ReadonlyG G c.instr)
    {p : Svm.Program} {i0 : Svm.InstrInfo} (ro : ReadonlyG G i0) {s : Svm.VmState} {e : Svm.InvokeCtx} {l : List Course}
    (h : LogRun (Log I Ours env n) p (Svm.syscallHandler env.features p.memCfg (Svm.executeInstrN n env)) env.features s e l) :
    KeptAt K D G sys e.txn → e.instr = i0 → ∀ c ∈ l, KeptAt K D G sys c.table ∧ ReadonlyG G c.instr := by
  induction h with
  | exit _ => intro _ _ _ hm; cases hm
  | next _ _ ih' => exact ih'
  | @plain s s' s'' e e' key l _ _ back _ ih' =>
    intro he hi
    have h' := PrecompileKeep.Calls.handler_on ro (PrecompileKeep.executeInstrN_spares env n) env.features p.memCfg key s' e ⟨he, hi⟩
    rw [back] at h'
    exact ih' h'.1 h'.2
  | @call s s' s'' e e' key abi callee U' u l₁ l₂ _ _ asks below back _ ih' =>
    intro he hi c hc
    rcases List.mem_append.1 hc with hc1 | hc2
    · obtain ⟨cas, t₁, fl, t₂, h1, h2, rfl, rfl⟩ := asks
      have hpulled : PrecompileKeep.Calls.On K D G sys i0 (pulled { vm := s', ctx := e, memCfg := p.memCfg }) :=
        ⟨he.pull (hi ▸ ro) _ _, hi⟩
      have ro_cal := PrecompileKeep.Calls.asked_readonly ro abi _ _ _ _ _ hpulled.2 h1
      have ht₁ := (PrecompileKeep.Calls.asked_on (K := K) (D := D) (G := G) (sys := sys) (i0 := i0) abi _ _ _ _ _).keep_of_eq h1 hpulled
      have ht₂ := (PrecompileKeep.Calls.given_on (K := K) (D := D) (sys := sys) ro cas).keep_of_eq h2 ht₁
      refine ih _ _ _ l₁ ro_cal ?_ below c hc1
      exact KeptAt.frame ht₂.1 rfl rfl rfl
    · have h' := PrecompileKeep.Calls.handler_on ro (PrecompileKeep.executeInstrN_spares env n) env.features p.memCfg key s' e ⟨he, hi⟩
      rw [back] at h'
      exact ih' h'.1 h'.2 c hc2

theorem log_kept : ∀ n U instr cu l, ReadonlyG G instr → KeptAt K D G sys U → Log I Ours env n U instr cu l →
    ∀ c ∈ l, KeptAt K D G sys c.table ∧ ReadonlyG G c.instr
  | 0, _, _, _, _, _, _, h => h.elim
  | n + 1, U, instr, cu, l, ro, hU, ⟨V, hp, h⟩ => by
    have hV : KeptAt K D G sys V := by
      rw [Svm.TxnCtx.push_ok hp]
      refine KeptAt.mark ?_ _
      exact hU.frame rfl rfl rfl
    rcases h with ⟨-, -, -, rfl⟩ | ⟨rp, d, sr, -, -, h⟩
    · intro _ hm; cases hm
    · rcases h with ⟨-, -, rfl⟩ | ⟨-, lr⟩
      · intro c hc
        obtain rfl := List.mem_singleton.1 hc
        exact ⟨hV.frame rfl rfl rfl, ro⟩
      · exact logRun_kept (log_kept n) ro lr (hV.frame rfl rfl rfl) rfl

theorem logAll_kept (tx : Svm.Txn) (writable : Array Bool)
    (ro : ∀ ix ∈ tx.instrs, ReadonlyG G (tx.instrInfo writable ix)) :
    ∀ fuel i t cu l, KeptAt K D G sys t → LogAll I Ours env tx writable t cu i fuel l →
      ∀ c ∈ l, KeptAt K D G sys c.table ∧ ReadonlyG G c.instr
  | 0, _, _, _, l, _, h => by subst h; intro _ hm; cases hm
  | fuel + 1, i, t, cu, l, ht, h => by
    unfold LogAll at h
    cases hx : tx.instrs[i]? with
    | none => rw [hx] at h; subst h; intro _ hm; cases hm
    | some ix =>
      rw [hx] at h
      obtain ⟨l₁, l₂, rfl, h1, h2⟩ := h
      have ro_ix := ro ix (Array.mem_of_getElem? hx)
      intro c hc
      rcases List.mem_append.1 hc with hc1 | hc2
      · exact log_kept _ _ _ _ _ ro_ix (ht.frame (t' := t.beginTopLevel (tx.instrInfo writable ix) i) rfl rfl rfl) h1 c hc1
      · exact logAll_kept tx writable ro fuel (i + 1) _ _ l₂
          (PrecompileKeep.executeTopLevel_spares env t (tx.instrInfo writable ix) cu i ro_ix ht) h2 c hc2

end

/-! ## An Ed25519 precompile instruction in a transaction ran and verified its records -/

section
variable {env : Svm.ExecEnv} {tx : Svm.Txn} {writable : Array Bool}

private theorem ed25519_step_at :
    ∀ (fuel i : Nat) (t : Svm.TxnCtx) (cu k : Nat) (ix : Svm.CompiledInstr),
      i ≤ k → tx.instrs.size - i ≤ fuel → tx.instrs[k]? = some ix →
      t.keys[ix.programIdx]? = some Svm.Pubkey.ed25519Precompile →
      (Svm.runInstructions env tx writable t cu i fuel).status = .ok () →
      ∃ t_k : Svm.TxnCtx, t_k.keys = t.keys ∧ t_k.txnInstrData = t.txnInstrData ∧
        Svm.Precompile.ed25519 t_k ix.data = .ok ()
  | 0, i, _, _, k, ix, hik, hfuel, hix, _, _ => by
    have hk := (Array.getElem?_eq_some_iff.1 hix).1
    omega
  | fuel + 1, i, t, cu, k, ix, hik, hfuel, hix, hpk, went => by
    have hk := (Array.getElem?_eq_some_iff.1 hix).1
    have hi : i < tx.instrs.size := Nat.lt_of_le_of_lt hik hk
    unfold Svm.runInstructions at went
    rw [Array.getElem?_eq_getElem hi] at went
    dsimp only at went
    have hok : (Svm.executeTopLevel env t (tx.instrInfo writable tx.instrs[i]) cu i).result = .ok () := by
      split at went
      · cases went
      · assumption
    by_cases heq : i = k
    · subst heq
      rw [Array.getElem?_eq_getElem hi] at hix
      rw [Option.some.inj hix] at hok
      unfold Svm.executeTopLevel Svm.executeInstr at hok
      cases hfree : Svm.maxInstructionStackDepth - (t.beginTopLevel (tx.instrInfo writable ix) i).stack.length with
      | zero =>
        rw [hfree] at hok
        unfold Svm.executeInstrN at hok
        split at hok <;> cases hok
      | succ n =>
        rw [hfree] at hok
        cases hp : (t.beginTopLevel (tx.instrInfo writable ix) i).push (tx.instrInfo writable ix) with
        | error e =>
          rw [Svm.executeInstrN_push_error n env _ _ cu hp] at hok
          cases hok
        | ok t_k =>
          have hdisp := (Svm.executeInstrN_succ n env _ t_k _ cu hp).2 hok
          have hkept : KeptAt t.keys t.txnInstrData (fun _ => False) default t_k := by
            rw [Svm.TxnCtx.push_ok hp]
            refine KeptAt.mark ?_ _
            exact ⟨rfl, rfl, fun _ f => f.elim⟩
          unfold Svm.dispatch at hdisp
          have hpk' : t_k.programKey? (tx.instrInfo writable ix) = some Svm.Pubkey.ed25519Precompile := by
            unfold Svm.TxnCtx.programKey? Svm.Txn.instrInfo
            dsimp only
            rw [hkept.keys]; exact hpk
          rw [hpk'] at hdisp
          cases hacc : t_k.accounts[(tx.instrInfo writable ix).programIdx]? with
          | none => simp [hacc] at hdisp
          | some prog =>
            simp only [hacc, show Svm.precompiles.contains Svm.Pubkey.ed25519Precompile = true from by decide, ite_true] at hdisp
            have hed : Svm.Precompile.execute Svm.Pubkey.ed25519Precompile t_k ix.data = Svm.Precompile.ed25519 t_k ix.data := by
              unfold Svm.Precompile.execute; simp
            have hres : Svm.Precompile.execute Svm.Pubkey.ed25519Precompile t_k ix.data = .ok () := Svm.Completion.ofExcept_ok.mp hdisp
            exact ⟨t_k, hkept.keys, hkept.datas, hed ▸ hres⟩
    · rw [hok] at went
      dsimp only at went
      have hkept := PrecompileKeep.executeTopLevel_spares (K := t.keys) (D := t.txnInstrData) (G := fun _ => False) (sys := default)
        env t (tx.instrInfo writable tx.instrs[i]) cu i ⟨fun _ _ f => f.elim⟩ ⟨rfl, rfl, fun _ f => f.elim⟩
      obtain ⟨t_k, hk', hd', hed⟩ := ed25519_step_at fuel (i + 1) _ _ k ix (by omega) (by omega) hix
        (by rw [hkept.keys]; exact hpk) went
      exact ⟨t_k, hk'.trans hkept.keys, hd'.trans hkept.datas, hed⟩

/-- Each record that the loop of a signature precompile went over has its three parts and verified. -/
private theorem verifyAll_record {t_k : Svm.TxnCtx} {d : ByteArray} {n sigSz keySz : Nat} {rs : Svm.Precompile.Records} {v : ByteArray → ByteArray → ByteArray → Bool}
    (h : Svm.Precompile.verifyAll t_k d n rs sigSz keySz v = .ok ()) {j : Nat} (hj : j < n) :
    let o := rs.codec.readAt rs.size d (rs.start + j * rs.size)
    ∃ sig key msg, Svm.Precompile.instrData t_k d o.sigIx o.sigOff sigSz = .ok sig ∧ Svm.Precompile.instrData t_k d o.keyIx o.keyOff keySz = .ok key ∧
      Svm.Precompile.instrData t_k d o.msgIx o.msgOff o.msgSz = .ok msg ∧ v sig key msg = true := by
  unfold Svm.Precompile.verifyAll at h
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i u hl
  obtain ⟨b, c, he⟩ := forIn_ok _ (by
    intro i b c e
    repeat' split at e
    all_goals first
      | (cases e; done)
      | (cases e; exact ⟨_, rfl⟩)) _ _ _ _ hl j (Nat.zero_le _) (by simp [Std.Legacy.Range.size]; omega)
  split at he
  · cases he
  rename_i sig h1
  split at he
  · cases he
  rename_i key h2
  split at he
  · cases he
  rename_i msg h3
  split at he
  · cases he
  rename_i hv
  exact ⟨sig, key, msg, h1, h2, h3, by simpa using hv⟩

theorem ed25519_record_ok {t_k : Svm.TxnCtx} {d : ByteArray} (hed : Svm.Precompile.ed25519 t_k d = .ok ())
    {j : Nat} (hj : j < (d.get! 0).toNat) :
    let o := Svm.Precompile.records16.codec.readAt 14 d (2 + j * 14)
    2 + (d.get! 0).toNat * 14 ≤ d.size ∧
    (∃ sig key msg,
      Svm.Precompile.instrData t_k d o.sigIx o.sigOff 64 = .ok sig ∧
      Svm.Precompile.instrData t_k d o.keyIx o.keyOff 32 = .ok key ∧
      Svm.Precompile.instrData t_k d o.msgIx o.msgOff o.msgSz = .ok msg ∧
      Svm.Crypto.Ed25519.verify msg sig key = true) ∧
    (o.sigIx = 0xFFFF → o.keyIx = 0xFFFF → o.msgIx = 0xFFFF →
      o.sigOff + 64 ≤ d.size ∧ o.keyOff + 32 ≤ d.size ∧ o.msgOff + o.msgSz ≤ d.size ∧
      Svm.Crypto.Ed25519.verify (d.extract o.msgOff (o.msgOff + o.msgSz))
        (d.extract o.sigOff (o.sigOff + 64)) (d.extract o.keyOff (o.keyOff + 32)) = true) := by
  unfold Svm.Precompile.ed25519 at hed
  by_cases hlt1 : d.size < Svm.Precompile.records16.bytes 1
  · simp only [hlt1, ite_true] at hed
    by_cases he0 : (decide (d.size = Svm.Precompile.records16.start) && decide (d.get! 0 = 0)) = true
    · have hz : d.get! 0 = 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he0; exact he0.2
      rw [hz, show (0 : UInt8).toNat = 0 from rfl] at hj; omega
    · rw [ite_eq_right he0] at hed; cases hed
  · simp only [hlt1, ite_false] at hed
    by_cases hbad : (decide ((d.get! 0).toNat = 0) || decide (d.size < Svm.Precompile.records16.bytes (d.get! 0).toNat)) = true
    · rw [ite_eq_left hbad] at hed; cases hed
    · rw [ite_eq_right hbad] at hed
      have hfit : 2 + (d.get! 0).toNat * 14 ≤ d.size := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hbad
        exact hbad.2
      obtain ⟨sig, key, msg, h1, h2, h3, hv⟩ := verifyAll_record hed hj
      have self_data : ∀ {off sz : Nat} {out : ByteArray},
          Svm.Precompile.instrData t_k d 0xFFFF off sz = .ok out → off + sz ≤ d.size ∧ out = d.extract off (off + sz) := by
        intro off sz out hh
        unfold Svm.Precompile.instrData at hh
        simp only [ite_true, pure, Except.pure, bind, Except.bind] at hh
        split at hh
        · cases hh
        · rename_i hle; cases hh; exact ⟨Nat.le_of_not_lt hle, rfl⟩
      refine ⟨hfit, ⟨sig, key, msg, h1, h2, h3, hv⟩, fun es ek em => ?_⟩
      have h1 : Svm.Precompile.instrData t_k d (Svm.Precompile.records16.codec.readAt 14 d (2 + j * 14)).sigIx (Svm.Precompile.records16.codec.readAt 14 d (2 + j * 14)).sigOff 64 = .ok sig := h1
      have h2 : Svm.Precompile.instrData t_k d (Svm.Precompile.records16.codec.readAt 14 d (2 + j * 14)).keyIx (Svm.Precompile.records16.codec.readAt 14 d (2 + j * 14)).keyOff 32 = .ok key := h2
      have h3 : Svm.Precompile.instrData t_k d (Svm.Precompile.records16.codec.readAt 14 d (2 + j * 14)).msgIx (Svm.Precompile.records16.codec.readAt 14 d (2 + j * 14)).msgOff (Svm.Precompile.records16.codec.readAt 14 d (2 + j * 14)).msgSz = .ok msg := h3
      rw [es] at h1; rw [ek] at h2; rw [em] at h3
      obtain ⟨b1, rfl⟩ := self_data h1
      obtain ⟨b2, rfl⟩ := self_data h2
      obtain ⟨b3, rfl⟩ := self_data h3
      exact ⟨b1, b2, b3, hv⟩

/-- In a transaction that ran to `.ok ()` with `tx.instrs.size ≤ fuel`, any Ed25519 precompile instruction
`tx.instrs[k]? = some ix` executed `Svm.Precompile.ed25519 t_k ix.data = .ok ()` in a context `t_k` with `t_k.keys = t.keys`
and `t_k.txnInstrData = t.txnInstrData`; hence every record `j < (ix.data.get! 0).toNat` with `sigIx = keyIx = msgIx = 0xFFFF`
has its signature, public key, and message in bounds of `ix.data` and verified by `Svm.Crypto.Ed25519.verify`. -/
theorem ed25519_ran {t : Svm.TxnCtx} {cu fuel k : Nat} {ix : Svm.CompiledInstr}
    (full : tx.instrs.size ≤ fuel)
    (went : (Svm.runInstructions env tx writable t cu 0 fuel).status = .ok ())
    (hix : tx.instrs[k]? = some ix)
    (hpk : t.keys[ix.programIdx]? = some Svm.Pubkey.ed25519Precompile) :
    ∃ t_k : Svm.TxnCtx, t_k.keys = t.keys ∧ t_k.txnInstrData = t.txnInstrData ∧
      Svm.Precompile.ed25519 t_k ix.data = .ok () ∧
      ∀ j, j < (ix.data.get! 0).toNat →
        let o := Svm.Precompile.records16.codec.readAt 14 ix.data (2 + j * 14)
        o.sigIx = 0xFFFF → o.keyIx = 0xFFFF → o.msgIx = 0xFFFF →
          o.sigOff + 64 ≤ ix.data.size ∧ o.keyOff + 32 ≤ ix.data.size ∧ o.msgOff + o.msgSz ≤ ix.data.size ∧
          Svm.Crypto.Ed25519.verify (ix.data.extract o.msgOff (o.msgOff + o.msgSz))
            (ix.data.extract o.sigOff (o.sigOff + 64)) (ix.data.extract o.keyOff (o.keyOff + 32)) = true := by
  obtain ⟨t_k, hk, hd, hed⟩ := ed25519_step_at fuel 0 t cu k ix (Nat.zero_le _) (by omega) hix hpk went
  exact ⟨t_k, hk, hd, hed, fun j hj => (ed25519_record_ok hed hj).2.2⟩

end

/-! ## Deserializing `Txn.instructionsSysvar` and `offsets16` from guest memory -/

section

private def instrBody (tx : Svm.Txn) (keys : Array Svm.Pubkey) (writable : Array Bool) (ix : Svm.CompiledInstr) : ByteArray :=
  ix.accounts.foldl (init := Svm.Bytes.le 2 ix.accounts.size) (fun b idx =>
    let flags : UInt8 := (if tx.isSigner idx then 1 else 0) + (if writable.getD idx false then 2 else 0)
    b ++ ByteArray.mk #[flags] ++ (keys[idx]?.getD .zero).bytes)
  ++ (keys[ix.programIdx]?.getD .zero).bytes
  ++ Svm.Bytes.le 2 ix.data.size ++ ix.data

private def offTable : List ByteArray → Nat → ByteArray
  | [], _ => ByteArray.empty
  | b :: bs, off => Svm.Bytes.le 2 off ++ offTable bs (off + b.size)

private def concatBytes : List ByteArray → ByteArray
  | [] => ByteArray.empty
  | b :: bs => b ++ concatBytes bs

private theorem le2_size (n : Nat) : (Svm.Bytes.le 2 n).size = 2 := by
  simp [Svm.Bytes.le, Path.zeros_size]

private theorem le2_loadLE {n : Nat} (hn : n < 65536) : Svm.loadLE (Svm.Bytes.le 2 n) 0 2 = n :=
  Svm.loadLE_storeLE_self _ _ _ _ (by rw [Path.zeros_size]; exact Nat.le_refl _)
    (by rw [show (256 : Nat) ^ 2 = 65536 from rfl]; exact hn)

private theorem accts_foldl (f : Nat → ByteArray) (hf : ∀ idx, (f idx).size = 33) :
    ∀ (l : List Nat) (acc : ByteArray),
      ∃ tail, l.foldl (fun b idx => b ++ f idx) acc = acc ++ tail ∧ tail.size = 33 * l.length
  | [], acc => ⟨ByteArray.empty, by simp, by simp⟩
  | idx :: rest, acc => by
    obtain ⟨tail, h1, h2⟩ := accts_foldl f hf rest (acc ++ f idx)
    refine ⟨f idx ++ tail, ?_, ?_⟩
    · rw [List.foldl_cons, h1, ByteArray.append_assoc]
    · rw [ByteArray.size_append, hf idx, h2, List.length_cons]; omega

private theorem instrBody_parts (tx : Svm.Txn) (keys : Array Svm.Pubkey) (writable : Array Bool) (ix : Svm.CompiledInstr) :
    (instrBody tx keys writable ix).size = 2 + 33 * ix.accounts.size + 34 + ix.data.size ∧
    Seg (instrBody tx keys writable ix) 0 (Svm.Bytes.le 2 ix.accounts.size) ∧
    Seg (instrBody tx keys writable ix) (2 + 33 * ix.accounts.size) (keys[ix.programIdx]?.getD .zero).bytes ∧
    Seg (instrBody tx keys writable ix) (2 + 33 * ix.accounts.size + 32) (Svm.Bytes.le 2 ix.data.size) ∧
    Seg (instrBody tx keys writable ix) (2 + 33 * ix.accounts.size + 34) ix.data := by
  let step := fun idx : Nat =>
    let flags : UInt8 := (if tx.isSigner idx then 1 else 0) + (if writable.getD idx false then 2 else 0)
    ByteArray.mk #[flags] ++ (keys[idx]?.getD .zero).bytes
  have hstep : ∀ idx, (step idx).size = 33 := fun idx => by
    show (ByteArray.mk #[_] ++ _).size = 33
    rw [ByteArray.size_append, Svm.Pubkey.size_eq]; rfl
  have hfold_eq : ix.accounts.foldl (init := Svm.Bytes.le 2 ix.accounts.size) (fun b idx =>
      let flags : UInt8 := (if tx.isSigner idx then 1 else 0) + (if writable.getD idx false then 2 else 0)
      b ++ ByteArray.mk #[flags] ++ (keys[idx]?.getD .zero).bytes)
      = ix.accounts.toList.foldl (fun b idx => b ++ step idx) (Svm.Bytes.le 2 ix.accounts.size) := by
    rw [← Array.foldl_toList]
    exact congrArg (fun f => List.foldl f (Svm.Bytes.le 2 ix.accounts.size) ix.accounts.toList) (funext fun b => funext fun _ => ByteArray.append_assoc (a := b))
  obtain ⟨tail, htail, htsz⟩ := accts_foldl step hstep ix.accounts.toList (Svm.Bytes.le 2 ix.accounts.size)
  rw [Array.length_toList] at htsz
  have hbody : instrBody tx keys writable ix =
      (Svm.Bytes.le 2 ix.accounts.size ++ tail) ++ (keys[ix.programIdx]?.getD .zero).bytes ++ Svm.Bytes.le 2 ix.data.size ++ ix.data := by
    unfold instrBody; rw [hfold_eq, htail]
  have hasz : (Svm.Bytes.le 2 ix.accounts.size ++ tail).size = 2 + 33 * ix.accounts.size := by
    rw [ByteArray.size_append, le2_size, htsz]
  have hpsz : ((Svm.Bytes.le 2 ix.accounts.size ++ tail) ++ (keys[ix.programIdx]?.getD .zero).bytes).size =
      2 + 33 * ix.accounts.size + 32 := by
    rw [ByteArray.size_append, hasz, Svm.Pubkey.size_eq]
  have hlsz : (((Svm.Bytes.le 2 ix.accounts.size ++ tail) ++ (keys[ix.programIdx]?.getD .zero).bytes) ++ Svm.Bytes.le 2 ix.data.size).size =
      2 + 33 * ix.accounts.size + 34 := by
    rw [ByteArray.size_append, hpsz, le2_size]
  rw [hbody]
  refine ⟨by rw [ByteArray.size_append, hlsz], ?_, ?_, ?_, ?_⟩
  · exact (Seg.refl _).inl.inl.inl.inl
  · have s := (Seg.refl ((Svm.Bytes.le 2 ix.accounts.size ++ tail) ++ (keys[ix.programIdx]?.getD .zero).bytes ++ Svm.Bytes.le 2 ix.data.size ++ ix.data)).inl.inl.inr
    rwa [Nat.zero_add, hasz] at s
  · have s := (Seg.refl ((Svm.Bytes.le 2 ix.accounts.size ++ tail) ++ (keys[ix.programIdx]?.getD .zero).bytes ++ Svm.Bytes.le 2 ix.data.size ++ ix.data)).inl.inr
    rwa [Nat.zero_add, hpsz] at s
  · have s := (Seg.refl ((Svm.Bytes.le 2 ix.accounts.size ++ tail) ++ (keys[ix.programIdx]?.getD .zero).bytes ++ Svm.Bytes.le 2 ix.data.size ++ ix.data)).inr
    rwa [Nat.zero_add, hlsz] at s

private theorem offTable_foldl : ∀ (bs : List ByteArray) (acc : ByteArray) (off : Nat),
    (bs.foldl (fun (p : ByteArray × Nat) b => (p.1 ++ Svm.Bytes.le 2 p.2, p.2 + b.size)) (acc, off)).1 = acc ++ offTable bs off
  | [], acc, _ => by simp [offTable]
  | b :: bs, acc, off => by
    rw [List.foldl_cons, offTable_foldl bs (acc ++ Svm.Bytes.le 2 off) (off + b.size), offTable, ByteArray.append_assoc]

private theorem offTable_size : ∀ (bs : List ByteArray) (off : Nat), (offTable bs off).size = 2 * bs.length
  | [], _ => rfl
  | b :: bs, off => by
    rw [offTable, ByteArray.size_append, le2_size, offTable_size bs (off + b.size), List.length_cons]; omega

private theorem offTable_seg : ∀ (bs : List ByteArray) (off k : Nat), k < bs.length →
    Seg (offTable bs off) (2 * k) (Svm.Bytes.le 2 (off + ((bs.take k).map ByteArray.size).sum))
  | [], _, _, hk => by simp at hk
  | b :: bs, off, 0, _ => by
    simp only [offTable, Nat.mul_zero, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
    exact (Seg.refl _).inl
  | b :: bs, off, k + 1, hk => by
    have ih := offTable_seg bs (off + b.size) k (by simp at hk; omega)
    unfold offTable
    have s := (Seg.refl (Svm.Bytes.le 2 off ++ offTable bs (off + b.size))).inr
    rw [Nat.zero_add, le2_size] at s
    have hsum : off + b.size + ((bs.take k).map ByteArray.size).sum = off + (((b :: bs).take (k + 1)).map ByteArray.size).sum := by
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega
    rw [← hsum]
    refine ⟨by have f := ih.fits; rw [le2_size] at f; rw [ByteArray.size_append, le2_size, le2_size]; omega, fun i hi => ?_⟩
    have fi := ih.fits
    rw [le2_size] at hi fi
    rw [show 2 * (k + 1) + i = 2 + (2 * k + i) by omega, s.get (2 * k + i) (by omega), ih.get i hi]

private theorem concatBytes_foldl : ∀ (bs : List ByteArray) (acc : ByteArray),
    bs.foldl (· ++ ·) acc = acc ++ concatBytes bs
  | [], acc => by simp [concatBytes]
  | b :: bs, acc => by
    rw [List.foldl_cons, concatBytes_foldl bs (acc ++ b), concatBytes, ByteArray.append_assoc]

private theorem concatBytes_size : ∀ (bs : List ByteArray), (concatBytes bs).size = (bs.map ByteArray.size).sum
  | [] => rfl
  | b :: bs => by rw [concatBytes, ByteArray.size_append, concatBytes_size bs, List.map_cons, List.sum_cons]

private theorem concatBytes_seg : ∀ (bs : List ByteArray) (k : Nat) (bk : ByteArray), bs[k]? = some bk →
    Seg (concatBytes bs) (((bs.take k).map ByteArray.size).sum) bk
  | [], _, _, h => by simp at h
  | b :: _, 0, bk, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [concatBytes, List.take_zero, List.map_nil, List.sum_nil]
    exact (Seg.refl _).inl
  | b :: bs, k + 1, bk, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := concatBytes_seg bs k bk h
    unfold concatBytes
    have s := (Seg.refl (b ++ concatBytes bs)).inr
    rw [Nat.zero_add] at s
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
    refine ⟨by have f := ih.fits; rw [ByteArray.size_append]; omega, fun i hi => ?_⟩
    have fi := ih.fits
    rw [Nat.add_assoc, s.get _ (by omega), ih.get i hi]

private theorem get16_word (b : UInt64 → UInt8) (a : UInt64) : get16 b a = wordOf b a .b2 := by
  exact (halves16 _ _).symm

private theorem load_b2_eq {g : GuestMem} (F : Flat g) {b : ByteArray} {base pos : Nat} {x : UInt64}
    (hmem : ∀ o, o < b.size → (memOf g).byte (.ofNat (base + o)) = b.get! o ∧ (memOf g).rd (.ofNat (base + o)))
    (hpos : pos + 2 ≤ b.size)
    (hld : g.load .b2 (.ofNat (base + pos)) = some x) :
    x.toNat = Svm.loadLE b pos 2 := by
  have hr : Readable g (.ofNat (base + pos)) 2 := fun i hi => by
    rw [ofNat_add, Nat.add_assoc]
    exact (hmem (pos + i) (by omega)).2
  have hw := Option.some.inj ((load_word F (w := .b2) hr).symm.trans hld)
  subst hw
  have h16 : wordOf (memOf g).byte (.ofNat (base + pos)) .b2 = (readU16LE b pos).toUInt64 := by
    rw [← get16_word]
    exact (readU16LE_eq b pos (memOf g).byte (.ofNat (base + pos)) fun i hi => by
      rw [ofNat_add, Nat.add_assoc]; exact (hmem (pos + i) (by omega)).1).symm
  rw [h16, UInt16.toNat_toUInt64, Refine.readU16LE_toNat]
  simp [Svm.loadLE]

private theorem load_b1_eq {g : GuestMem} (F : Flat g) {b : ByteArray} {base pos : Nat} {x : UInt64}
    (hmem : ∀ o, o < b.size → (memOf g).byte (.ofNat (base + o)) = b.get! o ∧ (memOf g).rd (.ofNat (base + o)))
    (hpos : pos < b.size)
    (hld : g.load .b1 (.ofNat (base + pos)) = some x) :
    x.toNat = (b.get! pos).toNat := by
  have hr : Readable g (.ofNat (base + pos)) 1 := fun i hi => by
    rw [ofNat_add, Nat.add_assoc]
    exact (hmem (pos + i) (by omega)).2
  have hw := Option.some.inj ((load_word F (w := .b1) hr).symm.trans hld)
  subst hw
  show ((memOf g).byte (.ofNat (base + pos))).toUInt64.toNat = _
  rw [(hmem pos hpos).1, UInt8.toNat_toUInt64]

private theorem entryWord_eq {g : GuestMem} (F : Flat g) {d : ByteArray} {w j k : Nat}
    (hmem : ∀ q, q < d.size → (memOf g).byte (.ofNat (w + q)) = d.get! q ∧ (memOf g).rd (.ofNat (w + q)))
    (hfit : 2 + 14 * (j + 1) ≤ d.size) (hk : k < 7) :
    entryWord g (w + 2 + 14 * j) k = Svm.loadLE d (2 + j * 14 + 2 * k) 2 := by
  have hpos : 2 + j * 14 + 2 * k + 2 ≤ d.size := by omega
  have hr : Readable g (.ofNat (w + (2 + j * 14 + 2 * k))) 2 := fun i hi => by
    rw [ofNat_add, Nat.add_assoc]
    exact (hmem (2 + j * 14 + 2 * k + i) (by omega)).2
  have hld := load_word F (w := .b2) hr
  have eq_addr : w + 2 + 14 * j + 2 * k = w + (2 + j * 14 + 2 * k) := by omega
  unfold entryWord
  rw [eq_addr, hld, Option.getD_some]
  exact load_b2_eq F hmem hpos hld

private theorem offsets16_readAt_eq (d : ByteArray) (pos : Nat) (hfit : pos + 14 ≤ d.size) :
    Svm.Precompile.records16.codec.readAt 14 d pos =
      { sigOff := Svm.loadLE d pos 2
        sigIx  := Svm.loadLE d (pos + 2) 2
        keyOff := Svm.loadLE d (pos + 4) 2
        keyIx  := Svm.loadLE d (pos + 6) 2
        msgOff := Svm.loadLE d (pos + 8) 2
        msgSz  := Svm.loadLE d (pos + 10) 2
        msgIx  := Svm.loadLE d (pos + 12) 2 } := by
  unfold Svm.Precompile.records16 Svm.Precompile.offsets16 Svm.Bincode.Codec.readAt
  rw [ite_eq_left hfit]
  simp only [Svm.Bincode.Codec.record, Svm.Bincode.Codec.field, Svm.Bincode.Codec.u16, Svm.Bincode.Codec.uint,
    Bind.bind, Pure.pure, Svm.Bincode.Codec.Fields.bind, Svm.Bincode.Codec.Fields.pure, StateT.bind, StateT.pure,
    Option.bind, Svm.Bincode.Rd.uint]
  have h : ∀ n, n ≤ 14 → ¬ d.size < pos + n := fun n hn => by omega
  simp [Nat.add_assoc, h]

private theorem seg_loadLE2 {b s : ByteArray} {pos : Nat} (h : Seg b pos s) (hs : 2 ≤ s.size) :
    Svm.loadLE b pos 2 = Svm.loadLE s 0 2 :=
  loadLE_congr 2 pos 0 fun k hk => by rw [Nat.zero_add]; exact h.get k (by omega)

/-- Deserializing `Ed25519At` against the preserved prefix of `tx.instructionsSysvar keys writable`. -/
theorem ed25519At_of_sysvar {g : GuestMem} (F : Flat g) {tx : Svm.Txn} {keys : Array Svm.Pubkey} {writable : Array Bool}
    {s k w wLen N : Nat} (hs : s < 2 ^ 40)
    (sysFit : (tx.instructionsSysvar keys writable).data.size ≤ 65536)
    (hmem : ∀ o, o + 2 < (tx.instructionsSysvar keys writable).data.size →
      (memOf g).byte (.ofNat (s + aData + o)) = (tx.instructionsSysvar keys writable).data.get! o ∧
      (memOf g).rd (.ofNat (s + aData + o)))
    (ed : Ed25519At g s k w wLen N) :
    ∃ ix : Svm.CompiledInstr,
      tx.instrs[k]? = some ix ∧
      keys[ix.programIdx]? = some Svm.Pubkey.ed25519Precompile ∧
      ix.data.size = wLen ∧
      (ix.data.get! 0).toNat = N ∧
      w + wLen < 2 ^ 42 ∧
      ∀ q, q < wLen → (memOf g).byte (.ofNat (w + q)) = ix.data.get! q ∧ (memOf g).rd (.ofNat (w + q)) := by
  have ad : aData = 88 := rfl
  let bs := (tx.instrs.map (instrBody tx keys writable)).toList
  let pre := Svm.Bytes.le 2 tx.instrs.size ++ offTable bs (2 + 2 * tx.instrs.size) ++ concatBytes bs
  have hsys_eq : (tx.instructionsSysvar keys writable).data = pre ++ Svm.Bytes.le 2 0 := by
    show Svm.Bytes.le 2 tx.instrs.size
        ++ ((tx.instrs.map (instrBody tx keys writable)).foldl (fun (p : ByteArray × Nat) b => (p.1 ++ Svm.Bytes.le 2 p.2, p.2 + b.size)) (ByteArray.empty, 2 + 2 * tx.instrs.size)).1
        ++ (tx.instrs.map (instrBody tx keys writable)).foldl (· ++ ·) ByteArray.empty ++ Svm.Bytes.le 2 0 = pre ++ Svm.Bytes.le 2 0
    rw [← Array.foldl_toList, offTable_foldl, ByteArray.empty_append,
      ← Array.foldl_toList, concatBytes_foldl, ByteArray.empty_append]
  have hbs_len : bs.length = tx.instrs.size := by simp [bs]
  have hpre_sz : pre.size = 2 + 2 * tx.instrs.size + (bs.map ByteArray.size).sum := by
    simp only [pre, ByteArray.size_append, le2_size, offTable_size, concatBytes_size, hbs_len]
  have hsys_sz : (tx.instructionsSysvar keys writable).data.size = pre.size + 2 := by
    rw [hsys_eq, ByteArray.size_append, le2_size]
  have hpre_seg : Seg (tx.instructionsSysvar keys writable).data 0 pre := by
    rw [hsys_eq]; exact (Seg.refl _).inl
  have hpre_mem : ∀ o, o < pre.size →
      (memOf g).byte (.ofNat (s + aData + o)) = pre.get! o ∧ (memOf g).rd (.ofNat (s + aData + o)) := fun o ho => by
    obtain ⟨b1, b2⟩ := hmem o (by omega)
    have sg := hpre_seg.get o ho
    rw [Nat.zero_add] at sg
    exact ⟨b1.trans sg, b2⟩
  have hbase : s + aData + pre.size < 2 ^ 42 := by omega
  -- 1. `k < tx.instrs.size` from `ed.within`.
  obtain ⟨num, hnum, hk_num⟩ := ed.within
  have s_cnt : Seg pre 0 (Svm.Bytes.le 2 tx.instrs.size) := (Seg.refl _).inl.inl
  have hnum_val : num.toNat = tx.instrs.size := by
    have := load_b2_eq F hpre_mem (pos := 0) (by omega) (by simpa only [Nat.add_zero] using hnum)
    rw [this, seg_loadLE2 s_cnt (Nat.le_of_eq (le2_size _).symm), le2_loadLE (by omega)]
  have hk : k < tx.instrs.size := by omega
  let ix := tx.instrs[k]
  have hbk : bs[k]? = some (instrBody tx keys writable ix) := by
    simp only [bs, Array.getElem?_toList, Array.getElem?_map, Array.getElem?_eq_getElem hk, Option.map_some, ix]
  -- 2. Offset `x` of instruction `k` in `pre`.
  obtain ⟨x, y, hx, hy, hlen, lenb, hw_eq, hpk_words⟩ := ed.entry
  let bodyOff := 2 + 2 * tx.instrs.size + ((bs.take k).map ByteArray.size).sum
  have s_off_tbl := offTable_seg bs (2 + 2 * tx.instrs.size) k (by omega)
  have s_tbl_in_pre : Seg pre 2 (offTable bs (2 + 2 * tx.instrs.size)) := by
    have s := (Seg.refl (Svm.Bytes.le 2 tx.instrs.size ++ offTable bs (2 + 2 * tx.instrs.size) ++ concatBytes bs)).inl.inr
    rwa [Nat.zero_add, le2_size] at s
  have s_off : Seg pre (2 * k + 2) (Svm.Bytes.le 2 bodyOff) := by
    refine ⟨by have f1 := s_tbl_in_pre.fits; have f2 := s_off_tbl.fits; rw [le2_size] at f2 ⊢; omega, fun i hi => ?_⟩
    have f2 := s_off_tbl.fits
    rw [le2_size] at hi f2
    rw [show 2 * k + 2 + i = 2 + (2 * k + i) by omega, s_tbl_in_pre.get _ (by omega), s_off_tbl.get i hi]
  -- 3. `instrBody` at `bodyOff` inside `pre`.
  have s_cat_in_pre : Seg pre (2 + 2 * tx.instrs.size) (concatBytes bs) := by
    have s := (Seg.refl (Svm.Bytes.le 2 tx.instrs.size ++ offTable bs (2 + 2 * tx.instrs.size) ++ concatBytes bs)).inr
    rwa [Nat.zero_add, ByteArray.size_append, le2_size, offTable_size, hbs_len] at s
  have s_body_in_cat := concatBytes_seg bs k _ hbk
  have s_body : Seg pre bodyOff (instrBody tx keys writable ix) := by
    refine ⟨by have f1 := s_cat_in_pre.fits; have f2 := s_body_in_cat.fits; dsimp only [bodyOff]; omega, fun i hi => ?_⟩
    have f2 := s_body_in_cat.fits
    dsimp only [bodyOff]
    rw [Nat.add_assoc, s_cat_in_pre.get _ (by omega), s_body_in_cat.get i hi]
  obtain ⟨bsz, s_accts, s_prog, s_dlen, s_data⟩ := instrBody_parts tx keys writable ix
  have body_fits : bodyOff + (2 + 33 * ix.accounts.size + 34 + ix.data.size) ≤ pre.size := by
    rw [← bsz]; exact s_body.fits
  have hx_val : x.toNat = bodyOff := by
    have := load_b2_eq F hpre_mem (pos := 2 * k + 2) (by have := s_off.fits; rw [le2_size] at this; exact this)
      (by simpa only [Nat.add_assoc] using hx)
    rw [this, seg_loadLE2 s_off (Nat.le_of_eq (le2_size _).symm), le2_loadLE (by omega)]
  -- Helper composing `s_body` with any sub-segment of `instrBody`.
  have sub_pre : ∀ {o : Nat} {sub : ByteArray}, Seg (instrBody tx keys writable ix) o sub → Seg pre (bodyOff + o) sub :=
    fun {o sub} hs_sub =>
      ⟨by have f1 := s_body.fits; have f2 := hs_sub.fits; omega, fun i hi => by
        have f2 := hs_sub.fits
        rw [Nat.add_assoc, s_body.get _ (by omega), hs_sub.get i hi]⟩
  -- 4. `y.toNat = ix.accounts.size` and `ix.data.size = wLen`.
  have hy_val : y.toNat = ix.accounts.size := by
    rw [hx_val] at hy
    have s_y := sub_pre s_accts
    rw [Nat.add_zero] at s_y
    have := load_b2_eq F hpre_mem (pos := bodyOff) (by have := s_y.fits; rw [le2_size] at this; exact this) hy
    rw [this, seg_loadLE2 s_y (Nat.le_of_eq (le2_size _).symm), le2_loadLE (by omega)]
  have hlen_val : wLen = ix.data.size := by
    rw [hx_val, hy_val] at hlen
    have s_l := sub_pre s_dlen
    have := load_b2_eq F hpre_mem (pos := bodyOff + (2 + 33 * ix.accounts.size + 32))
      (by have := s_l.fits; rw [le2_size] at this; exact this)
      (by simpa only [Nat.add_assoc] using hlen)
    rw [lit_toNat (by omega)] at this
    rw [this, seg_loadLE2 s_l (Nat.le_of_eq (le2_size _).symm), le2_loadLE (by omega)]
  -- 5. Program key is `Svm.Pubkey.ed25519Precompile`.
  have hpk_eq : keys[ix.programIdx]?.getD .zero = Svm.Pubkey.ed25519Precompile := by
    apply pubkey_of_words fun j hj => ?_
    have s_p := sub_pre s_prog
    have hr : Readable g (.ofNat (s + aData + (bodyOff + (2 + 33 * ix.accounts.size)) + 8 * j)) 8 := fun i hi => by
      have fp := s_p.fits
      rw [Svm.Pubkey.size_eq] at fp
      rw [ofNat_add, show s + aData + (bodyOff + (2 + 33 * ix.accounts.size)) + 8 * j + i =
        s + aData + (bodyOff + (2 + 33 * ix.accounts.size) + (8 * j + i)) by omega]
      exact (hpre_mem _ (by omega)).2
    have hwd : wd g (s + aData + bodyOff + 2 + 33 * ix.accounts.size + 8 * j) =
        some (readU64LE (keys[ix.programIdx]?.getD .zero).bytes (8 * j)) := by
      have fp := s_p.fits
      rw [Svm.Pubkey.size_eq] at fp
      have eq1 : s + aData + bodyOff + 2 + 33 * ix.accounts.size + 8 * j =
          s + aData + (bodyOff + (2 + 33 * ix.accounts.size)) + 8 * j := by omega
      rw [eq1]
      refine (load_word F (w := .b8) hr).trans (congrArg some (word_bytes fun i hi => ?_))
      have eq2 : s + aData + (bodyOff + (2 + 33 * ix.accounts.size)) + 8 * j + i =
          s + aData + (bodyOff + (2 + 33 * ix.accounts.size) + (8 * j + i)) := by omega
      rw [eq2, (hpre_mem _ (by omega)).1, s_p.get (8 * j + i) (by rw [Svm.Pubkey.size_eq]; omega)]
    rw [hx_val, hy_val] at hpk_words
    have h1 := (hpk_words j hj).symm.trans hwd
    rw [Ran.word_at]
    refine Option.some.inj (h1.symm.trans ?_)
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> decide
  have hpk_some : keys[ix.programIdx]? = some Svm.Pubkey.ed25519Precompile := by
    cases hget : keys[ix.programIdx]? with
    | none =>
      rw [hget, Option.getD_none] at hpk_eq
      exact absurd hpk_eq (by decide)
    | some p =>
      rw [hget, Option.getD_some] at hpk_eq
      exact congrArg some hpk_eq
  -- 6. Data bytes `[w .. w + wLen)` and count byte `N`.
  have s_d := sub_pre s_data
  have hw_addr : w = s + aData + (bodyOff + (2 + 33 * ix.accounts.size + 34)) := by
    rw [hw_eq, hx_val, hy_val]; omega
  have hd_mem : ∀ q, q < ix.data.size →
      (memOf g).byte (.ofNat (w + q)) = ix.data.get! q ∧ (memOf g).rd (.ofNat (w + q)) := fun q hq => by
    have fd := s_d.fits
    rw [hw_addr, show s + aData + (bodyOff + (2 + 33 * ix.accounts.size + 34)) + q =
      s + aData + (bodyOff + (2 + 33 * ix.accounts.size + 34) + q) by omega]
    obtain ⟨m1, m2⟩ := hpre_mem (bodyOff + (2 + 33 * ix.accounts.size + 34) + q) (by omega)
    exact ⟨m1.trans (s_d.get q hq), m2⟩
  obtain ⟨hc, Nb, lpos, _⟩ := ed.count
  have hN_val : (ix.data.get! 0).toNat = N := by
    have h0 : 0 < ix.data.size := by omega
    have := load_b1_eq F (b := ix.data) (base := w) (pos := 0) hd_mem h0
      (by simpa only [Nat.add_zero] using hc)
    rw [lit_toNat (by omega)] at this
    exact this.symm
  exact ⟨ix, Array.getElem?_eq_getElem hk, hpk_some, hlen_val.symm, hN_val, by omega,
    fun q hq => hd_mem q (by omega)⟩

private theorem extract_eq_bytesAt {g : GuestMem} {d : ByteArray} {w off len : Nat}
    (hmem : ∀ q, q < d.size → (memOf g).byte (.ofNat (w + q)) = d.get! q ∧ (memOf g).rd (.ofNat (w + q)))
    (hfit : off + len ≤ d.size) :
    d.extract off (off + len) = ⟨(Vault.bytesAt g (.ofNat (w + off)) len).toArray⟩ := by
  have hz : (⟨(Vault.bytesAt g (.ofNat (w + off)) len).toArray⟩ : ByteArray).size = len := by
    show (Vault.bytesAt g (.ofNat (w + off)) len).toArray.size = len
    rw [List.size_toArray, Vault.bytesAt, List.length_map, List.length_range]
  apply Cpi.ba_ext
  · rw [hz, ByteArray.size_extract]; omega
  · intro i hi
    have hi' : i < len := by first | (rw [hz] at hi; exact hi) | (rw [ByteArray.size_extract] at hi; omega)
    rw [Cpi.get_extract _ _ _ _ (by omega)]
    show d.get! (off + i) = ((Vault.bytesAt g (.ofNat (w + off)) len).toArray)[i]!
    rw [getElem!_pos _ _ (by simp [Vault.bytesAt]; exact hi'), List.getElem_toArray]
    simp only [Vault.bytesAt, List.getElem_map, List.getElem_range, ofNat_add]
    rw [show w + off + i = w + (off + i) by omega, (hmem (off + i) (by omega)).1]

private theorem extract_eq_keyOfDg {g : GuestMem} (F : Flat g) {d : ByteArray} {w off : Nat} {dg : Dg}
    (hmem : ∀ q, q < d.size → (memOf g).byte (.ofNat (w + q)) = d.get! q ∧ (memOf g).rd (.ofNat (w + q)))
    (hfit : off + 32 ≤ d.size)
    (hdg : Vault.dgOf g (.ofNat (w + off)) = dg) :
    d.extract off (off + 32) = (keyOfDg dg).bytes := by
  subst hdg
  apply bytes_of_words (by simp [ByteArray.size_extract]; omega) (Svm.Pubkey.size_eq _)
  intro j hj
  have hr : ∀ m, m < 4 → Readable g (.ofNat (w + off + 8 * m)) 8 := fun m hm i hi => by
    rw [ofNat_add, show w + off + 8 * m + i = w + (off + 8 * m + i) by omega]
    exact (hmem (off + 8 * m + i) (by omega)).2
  have hload : ∀ m, m < 4 → wd g (w + off + 8 * m) = some (wordAt (d.extract off (off + 32)) m) := fun m hm => by
    refine (load_word F (w := .b8) (hr m hm)).trans (congrArg some ?_)
    rw [word_at]
    refine word_bytes fun i hi => ?_
    rw [show w + off + 8 * m + i = w + (off + (8 * m + i)) by omega,
      (hmem (off + (8 * m + i)) (by omega)).1, Cpi.get_extract _ _ _ _ (by omega)]
  have hdg_eq : Vault.dgOf g (.ofNat (w + off)) = dg4 (wordAt (d.extract off (off + 32))) := by
    refine dgOf_load F fun m hm => ?_
    rw [ofNat_add]; exact hload m hm
  rw [hdg_eq, show (keyOfDg (dg4 (wordAt (d.extract off (off + 32))))).bytes = keyB (dg4 (wordAt (d.extract off (off + 32)))) from rfl,
    word_keyB _ j hj]
  unfold dg4
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp

/-! ## Signatures read from the instructions sysvar by a `Course` in a transaction were verified -/

private theorem story_mem {I : Svm.Pubkey} {Ours : Svm.Pubkey → Prop} {T u : Svm.TxnCtx} {l : List Course}
    (h : Story I Ours T l u) :
    ∀ c ∈ l, c.table.programKey? c.instr = some I ∧ c.Set ∧ c.done.result = .ok () := by
  induction h with
  | still => intro _ hm; cases hm
  | others _ _ _ ih => exact ih
  | ran _ c _ _ own set ok ih =>
    intro c' hc'
    rcases List.mem_append.1 hc' with hc1 | hc2
    · exact ih c' hc1
    · obtain rfl := List.mem_singleton.1 hc2
      exact ⟨own, set, ok⟩

/-- General signature extraction for any `Course` in a transaction step whose guest memory satisfies `Ed25519At` on one of
its accounts (`i_sys < cnt`) and a 14-byte signature entry `j < N`: covers `CERTIFY`, `vouchedBy`, and `signedF`. -/
theorem ed25519At_verified {out : Assembled} {Q : Asked} {I : Svm.Pubkey} {Vs : Dg → Prop}
    {B : Svm.Pubkey → Svm.Account} {env : Svm.ExecEnv} {tx : Svm.Txn} {writable : Array Bool}
    {t : Svm.TxnCtx} {cu fuel : Nat} {l : List Course}
    (built : build = .ok out) (ownI : I ≠ Svm.Pubkey.systemProgram) (apart : ¬ Ours I Vs Svm.Pubkey.sysvarInstructions)
    (native : Svm.SystemNative t) (loader : Svm.Pubkey.nativeLoader ∉ t.keys)
    (sysvar : ∀ i, t.keys[i]? = some Svm.Pubkey.sysvarInstructions →
      t.accounts[i]? = some (tx.instructionsSysvar t.keys writable) ∧ writable.getD i false = false)
    (sysvarFit : (tx.instructionsSysvar t.keys writable).data.size ≤ 65536)
    (instrData : t.txnInstrData = tx.instrs.map (·.data))
    (full : tx.instrs.size ≤ fuel)
    (went_tx : (Svm.runInstructions env tx writable t cu 0 fuel).status = .ok ())
    (log : LogAll I (Ours I Vs) env tx writable t cu 0 fuel l)
    (fair : ∀ c ∈ l, Fair out Q I Vs ⟨B, c⟩)
    {c : Course} (hc : c ∈ l)
    {g : GuestMem} {cnt D l_ix : Nat} {A L : Nat → Nat}
    (wk : Walks c.runtime (guest c.start.mem) g) (Bg : Began (guest c.start.mem) g cnt A L D l_ix)
    {i_sys k w wLen N j msgLen : Nat} {keyDg : Dg} {msgBytes : List UInt8}
    (hi_sys : i_sys < cnt)
    (ed : Ed25519At g (A i_sys) k w wLen N)
    (hj : j < N)
    (hhere : entryWord g (w + 2 + 14 * j) 1 = 0xffff ∧
             entryWord g (w + 2 + 14 * j) 3 = 0xffff ∧
             entryWord g (w + 2 + 14 * j) 6 = 0xffff)
    (hkey : Vault.dgOf g (.ofNat (w + entryWord g (w + 2 + 14 * j) 2)) = keyDg)
    (hlong : entryWord g (w + 2 + 14 * j) 5 = msgLen)
    (hsaid : Vault.bytesAt g (.ofNat (w + entryWord g (w + 2 + 14 * j) 4)) msgLen = msgBytes) :
    ∃ (ix : Svm.CompiledInstr),
      tx.instrs[k]? = some ix ∧
      let sigOff := entryWord g (w + 2 + 14 * j) 0
      sigOff + 64 ≤ ix.data.size ∧
      Svm.Crypto.Ed25519.verify ⟨msgBytes.toArray⟩ (ix.data.extract sigOff (sigOff + 64)) (keyOfDg keyDg).bytes = true := by
  let G : Nat → Prop := fun idx => t.keys[idx]? = some Svm.Pubkey.sysvarInstructions
  let sys := tx.instructionsSysvar t.keys writable
  have h0 : KeptAt t.keys (tx.instrs.map (·.data)) G sys t :=
    ⟨rfl, instrData, fun i _ hk => ⟨sys, (sysvar i hk).1, rfl, rfl, fun _ _ => rfl⟩⟩
  have hro_all : ∀ ix ∈ tx.instrs, ReadonlyG G (tx.instrInfo writable ix) := fun ix _ =>
    ⟨fun a ha hg => by rw [Svm.Txn.instrInfo_writable tx writable ix ha]; exact (sysvar a.indexInTxn hg).2⟩
  have hkept_c := (logAll_kept tx writable hro_all fuel 0 t cu l h0 log c hc).1
  have hstory := (told_all loader ownI apart tx writable fuel 0 t cu l ⟨rfl, native⟩ log went_tx).1
  obtain ⟨own_c, set_c, ok_c⟩ := story_mem hstory c hc
  have fc := fair c hc
  obtain ⟨s', e', w_c⟩ := went (x := ⟨B, c⟩) (built_v3 built) fc set_c ok_c
  obtain ⟨pk, Buf⟩ := c.buffer_is w_c.older fc.clean
  obtain ⟨one, buf, -⟩ := course_run (x := ⟨B, c⟩) fc w_c.older (by rw [Buf.regions]; simp [Cpi.flatRegions, Refine.wholeRegion]) w_c.ran w_c.zero
  have T := runtime_tidy (clock := c.clock) (rent := c.rent) (inv := c.recorded)
  have f := found c w_c.older fc.clean T one buf wk Bg
  -- Account `i_sys` in `c` is `sysvarInstructions`.
  obtain ⟨ksys, asys, hksys, hasys⟩ := idx_there fc.clean (f.count ▸ hi_sys)
  have hkey_sys : keyOf_ g A i_sys = dgK Svm.Pubkey.sysvarInstructions := by
    refine dgOf_load Bg.flat fun m hm => ?_
    rw [ofNat_add]
    refine (ed.sysvar m hm).trans ?_
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;> decide
  have rfl_ksys : ksys = Svm.Pubkey.sysvarInstructions :=
    dgK_inj ((f.key i_sys ksys hi_sys hksys).symm.trans hkey_sys)
  subst rfl_ksys
  have hksys_t : t.keys[idxOf c.instr i_sys]? = some Svm.Pubkey.sysvarInstructions := by
    rwa [← hkept_c.keys]
  obtain ⟨asys', hasys', _, hsz_sys, hpre_sys⟩ := hkept_c.sysvar (idxOf c.instr i_sys) hksys_t hksys_t
  rw [hasys] at hasys'; cases hasys'
  have sh_sys := f.shows_ i_sys asys hi_sys hasys
  have hmem_sys : ∀ o, o + 2 < sys.data.size →
      (memOf g).byte (.ofNat (A i_sys + aData + o)) = sys.data.get! o ∧ (memOf g).rd (.ofNat (A i_sys + aData + o)) := fun o ho => by
    obtain ⟨m1, m2⟩ := sh_sys.data o (by rw [hsz_sys]; omega)
    rw [Nat.add_assoc]
    exact ⟨m1.trans (hpre_sys o ho), m2⟩
  -- Deserialize `Ed25519At` to `tx.instrs[k]? = some ix`.
  obtain ⟨ix, hix, hpk_ix, hdsz, hN_eq, hw_bound, hd_mem⟩ :=
    ed25519At_of_sysvar Bg.flat (f.low i_sys hi_sys).2 sysvarFit hmem_sys ed
  -- Run `ed25519_ran` on instruction `k`.
  obtain ⟨t_k, _, _, _, hrec⟩ := ed25519_ran full went_tx hix hpk_ix
  have hj_ix : j < (ix.data.get! 0).toNat := by omega
  have hfit_j : 2 + 14 * (j + 1) ≤ ix.data.size := by
    obtain ⟨_, _, _, hfitN⟩ := ed.count; omega
  have hw_d : w + ix.data.size < 2 ^ 42 := by rwa [hdsz]
  have hd_mem' : ∀ q, q < ix.data.size → (memOf g).byte (.ofNat (w + q)) = ix.data.get! q ∧ (memOf g).rd (.ofNat (w + q)) :=
    fun q hq => hd_mem q (hdsz ▸ hq)
  have ho_eq := offsets16_readAt_eq ix.data (2 + j * 14) (by omega)
  have ew0 := entryWord_eq Bg.flat hd_mem' hfit_j (k := 0) (by decide)
  have ew1 := entryWord_eq Bg.flat hd_mem' hfit_j (k := 1) (by decide)
  have ew2 := entryWord_eq Bg.flat hd_mem' hfit_j (k := 2) (by decide)
  have ew3 := entryWord_eq Bg.flat hd_mem' hfit_j (k := 3) (by decide)
  have ew4 := entryWord_eq Bg.flat hd_mem' hfit_j (k := 4) (by decide)
  have ew5 := entryWord_eq Bg.flat hd_mem' hfit_j (k := 5) (by decide)
  have ew6 := entryWord_eq Bg.flat hd_mem' hfit_j (k := 6) (by decide)
  simp only [Nat.mul_zero, Nat.add_zero] at ew0
  have hv := hrec j hj_ix
  dsimp only at hv
  rw [ho_eq] at hv
  dsimp only at hv
  rw [← ew0, ← ew1, ← ew2, ← ew3, ← ew4, ← ew5, ← ew6] at hv
  obtain ⟨bsig, bkey, bmsg, hver⟩ := hv hhere.1 hhere.2.1 hhere.2.2
  rw [hlong] at bmsg hver
  have hmsg_eq : ix.data.extract (entryWord g (w + 2 + 14 * j) 4) (entryWord g (w + 2 + 14 * j) 4 + msgLen) =
      ⟨msgBytes.toArray⟩ := by
    rw [extract_eq_bytesAt hd_mem' bmsg, hsaid]
  have hkey_eq : ix.data.extract (entryWord g (w + 2 + 14 * j) 2) (entryWord g (w + 2 + 14 * j) 2 + 32) =
      (keyOfDg keyDg).bytes :=
    extract_eq_keyOfDg Bg.flat hd_mem' bkey hkey
  rw [hmsg_eq, hkey_eq] at hver
  exact ⟨ix, hix, bsig, hver⟩

/-- **The signatures of a certificate were verified**: for any `Course` `c ∈ l` of the vault's program in a transaction that went through, whose
guest memory holds `Certificate c.runtime g cnt A D l_ix k w N e`, for every `j < N` there is a 64-byte signature `sig`
in instruction `k`'s data verified by `Svm.Crypto.Ed25519.verify` over the 120-byte certified statement at `D + 2` under
the key (`Stakers.sKey`) of the staker's record that is account `A (j + 2)`. -/
theorem certified_was_signed {out : Assembled} {Q : Asked} {I : Svm.Pubkey} {Vs : Dg → Prop}
    {B : Svm.Pubkey → Svm.Account} {env : Svm.ExecEnv} {tx : Svm.Txn} {writable : Array Bool}
    {t : Svm.TxnCtx} {cu fuel : Nat} {l : List Course}
    (built : build = .ok out) (ownI : I ≠ Svm.Pubkey.systemProgram) (apart : ¬ Ours I Vs Svm.Pubkey.sysvarInstructions)
    (native : Svm.SystemNative t) (loader : Svm.Pubkey.nativeLoader ∉ t.keys)
    (sysvar : ∀ i, t.keys[i]? = some Svm.Pubkey.sysvarInstructions →
      t.accounts[i]? = some (tx.instructionsSysvar t.keys writable) ∧ writable.getD i false = false)
    (sysvarFit : (tx.instructionsSysvar t.keys writable).data.size ≤ 65536)
    (instrData : t.txnInstrData = tx.instrs.map (·.data))
    (full : tx.instrs.size ≤ fuel)
    (went_tx : (Svm.runInstructions env tx writable t cu 0 fuel).status = .ok ())
    (log : LogAll I (Ours I Vs) env tx writable t cu 0 fuel l)
    (fair : ∀ c ∈ l, Fair out Q I Vs ⟨B, c⟩)
    {c : Course} (hc : c ∈ l)
    {g : GuestMem} {cnt D l_ix k w N : Nat} {A L : Nat → Nat} {e : UInt64}
    (wk : Walks c.runtime (guest c.start.mem) g) (Bg : Began (guest c.start.mem) g cnt A L D l_ix)
    (cert : Certificate c.runtime g cnt A D l_ix k w N e) :
    ∀ j, j < N → ∃ sig : ByteArray, sig.size = 64 ∧
      Svm.Crypto.Ed25519.verify
        ⟨(Vault.bytesAt g (.ofNat (D + 2)) finalLen).toArray⟩
        sig
        (keyOfDg (Vault.dgOf g (.ofNat (A (j + 2) + sf Stakers.sKey)))).bytes = true := by
  intro j hj
  obtain ⟨wLen, ed, hsigned⟩ := cert.sigs
  have sb := hsigned j hj
  have hi1 : 1 < cnt := by have := cert.all; omega
  obtain ⟨ix, _, bsig, hver⟩ := ed25519At_verified (i_sys := 1) (msgLen := finalLen) (keyDg := Vault.dgOf g (.ofNat (A (j + 2) + sf Stakers.sKey)))
    (msgBytes := Vault.bytesAt g (.ofNat (D + 2)) finalLen) built ownI apart native loader sysvar sysvarFit instrData full went_tx log fair
    hc wk Bg hi1 ed hj sb.here sb.key sb.long sb.said
  generalize entryWord g (w + 2 + 14 * j) 0 = o at bsig hver
  refine ⟨ix.data.extract o (o + 64), ?_, hver⟩
  rw [ByteArray.size_extract]; omega

end

#assert_std_axioms logAll_kept ed25519_record_ok ed25519_ran ed25519At_of_sysvar ed25519At_verified certified_was_signed
end SolanaLift.Ran
