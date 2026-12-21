import SolanaLift.Path.CutLeaf
import Trjitt.Decompile.CheckedInput
import Trjitt.Decompile.Owner

/-!
# The SPL Token paths on current mainnet's input

`#cut_path` on the two paths trjitt lifts out of the mainnet token program, and the proof that
every input access of each lies inside one of the runtime's regions: the headers and the
instruction data in metadata regions, the token fields in the accounts' data regions, the two
balance stores in data regions the program may change (`transferChecked_access`,
`transfer_access`).
-/

namespace SolanaLift.CutRun
open Trjitt Trjitt.Sbpf Trjitt.Decompile SolanaLift.Path SolanaLift.Refine

set_option autoImplicit false

section
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
set_option synthInstance.maxSize 2048

#cut_path Trjitt.Decompile.SplToken.transfer
#cut_path Trjitt.Decompile.SplToken.transferChecked
end

/-- `Acc` over the list of regions. -/
theorem acc_of {sh : RunShape} {l : List RegionShape} (h : sh.regions = l.toArray) {i len : Nat} {wr : Bool}
    (e : ∃ r ∈ l, r.off ≤ i ∧ i + len ≤ r.off + r.size ∧ (wr = true → r.writable = true)) :
    Acc sh i len wr := by
  obtain ⟨r, hr, p⟩ := e
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
  exact ⟨k, by rw [h]; simpa using hk, by simpa only [h, List.getElem_toArray] using p⟩

variable {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {acc : Nat → Svm.Account}

theorem posOf_fresh {i : Nat} (hi : i < instr.accounts.size)
    (fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (acc i)) :
    posOf t instr i = .acct (instr.accounts.getD i default).isSigner
      (instr.accounts.getD i default).isWritable (acc i).executable (acc i).data.size := by
  have : acctOf t instr i = acc i := by simp only [acctOf, hacc i hi, Option.getD_some]
  simp only [posOf, fresh i hi, this]

set_option maxRecDepth 48000 in
/-- The runtime's regions for source, mint, destination and authority. -/
theorem checked_regions (cfg : Svm.SerializeCfg) (W : Nat → Bool) (count : instr.accounts.size = 4)
    (fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (acc i))
    (s₀ : (acc 0).data.size = 165) (s₁ : (acc 1).data.size = 82) (s₂ : (acc 2).data.size = 165) :
    (Shape.of cfg t instr).mapped W = [⟨0, 96, true⟩, ⟨96, 165, W 0⟩, ⟨10501, 99, true⟩, ⟨10600, 82, W 1⟩,
      ⟨20922, 102, true⟩, ⟨21024, 165, W 2⟩, ⟨31429, 99, true⟩, ⟨31528, (acc 3).data.size, W 3⟩,
      ⟨31528 + (acc 3).data.size + 10240,
        (Shape.of cfg t instr).size - (31528 + (acc 3).data.size + 10240), true⟩].toArray := by
  have h : (Shape.of cfg t instr).accounts = [posOf t instr 0, posOf t instr 1, posOf t instr 2, posOf t instr 3] := by
    show posList t instr instr.accounts.size = _
    rw [count]; rfl
  unfold Shape.mapped
  rw [h, posOf_fresh (by omega) fresh hacc, posOf_fresh (by omega) fresh hacc, posOf_fresh (by omega) fresh hacc,
    posOf_fresh (by omega) fresh hacc, s₀, s₁, s₂]
  simp [mfold, mstep, Layout.aligned]

set_option maxRecDepth 48000 in
/-- The runtime's regions for source, destination and authority. -/
theorem transfer_regions (cfg : Svm.SerializeCfg) (W : Nat → Bool) (count : instr.accounts.size = 3)
    (fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (acc i))
    (s₀ : (acc 0).data.size = 165) (s₁ : (acc 1).data.size = 165) :
    (Shape.of cfg t instr).mapped W = [⟨0, 96, true⟩, ⟨96, 165, W 0⟩, ⟨10501, 99, true⟩, ⟨10600, 165, W 1⟩,
      ⟨21005, 99, true⟩, ⟨21104, (acc 2).data.size, W 2⟩,
      ⟨21104 + (acc 2).data.size + 10240,
        (Shape.of cfg t instr).size - (21104 + (acc 2).data.size + 10240), true⟩].toArray := by
  have h : (Shape.of cfg t instr).accounts = [posOf t instr 0, posOf t instr 1, posOf t instr 2] := by
    show posList t instr instr.accounts.size = _
    rw [count]; rfl
  unfold Shape.mapped
  rw [h, posOf_fresh (by omega) fresh hacc, posOf_fresh (by omega) fresh hacc, posOf_fresh (by omega) fresh hacc,
    s₀, s₁]
  simp [mfold, mstep, Layout.aligned]

local macro "region_acc" h:ident : tactic =>
  `(tactic| (
    refine acc_of $h ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      Bool.false_eq_true, false_implies, true_implies, and_true]
    omega))

set_option maxHeartbeats 2000000 in
/-- **Every access of the TransferChecked path is inside a region.** -/
theorem transferChecked_access {l : SplToken.CheckedLengths} {b : ByteArray} (inp : SplToken.CheckedInput l b)
    {sh : RunShape} {W : Nat → Bool} (w₀ : W 0 = true) (w₂ : W 2 = true)
    (hr : sh.regions = [⟨0, 96, true⟩, ⟨96, 165, W 0⟩, ⟨10501, 99, true⟩, ⟨10600, 82, W 1⟩,
      ⟨20922, 102, true⟩, ⟨21024, 165, W 2⟩, ⟨31429, 99, true⟩, ⟨31528, l.owner.toNat, W 3⟩,
      ⟨31528 + l.owner.toNat + 10240, b.size - (31528 + l.owner.toNat + 10240), true⟩].toArray) :
    transferCheckedAccess sh b := by
  have hs := inp.size
  rw [inp.offsets.2.2.2] at hs
  have al : l.owner.toNat ≤ Layout.aligned l.owner.toNat := by unfold Layout.aligned; omega
  unfold transferCheckedAccess
  rw [show offset (base + ((readU64LE b 31520 + 7) &&& 18446744073709551608) + 41776) 0 = _ from
      inp.ptr 41776 (by decide),
    show offset (base + ((readU64LE b 31520 + 7) &&& 18446744073709551608) + 41784) 0 = _ from
      inp.ptr 41784 (by decide),
    show offset (base + ((readU64LE b 31520 + 7) &&& 18446744073709551608) + 41785) 0 = _ from
      inp.ptr 41785 (by decide),
    show offset (base + ((readU64LE b 31520 + 7) &&& 18446744073709551608) + 41793) 0 = _ from
      inp.ptr 41793 (by decide)]
  rw [show UInt64.toNat 41776 = 41776 from rfl, show UInt64.toNat 41784 = 41784 from rfl,
    show UInt64.toNat 41785 = 41785 from rfl, show UInt64.toNat 41793 = 41793 from rfl]
  rw [w₀, w₂] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals region_acc hr

set_option maxHeartbeats 2000000 in
/-- **Every access of the Transfer path is inside a region.** -/
theorem transfer_access {l : SplToken.Lengths} {b : ByteArray} (inp : SplToken.OwnerInput l b)
    {sh : RunShape} {W : Nat → Bool} (w₀ : W 0 = true) (w₁ : W 1 = true)
    (hr : sh.regions = [⟨0, 96, true⟩, ⟨96, 165, W 0⟩, ⟨10501, 99, true⟩, ⟨10600, 165, W 1⟩,
      ⟨21005, 99, true⟩, ⟨21104, l.owner.toNat, W 2⟩,
      ⟨21104 + l.owner.toNat + 10240, b.size - (21104 + l.owner.toNat + 10240), true⟩].toArray) :
    transferAccess sh b := by
  have hs := inp.size
  rw [inp.offsets.2.2] at hs
  have al : l.owner.toNat ≤ Layout.aligned l.owner.toNat := by unfold Layout.aligned; omega
  unfold transferAccess
  simp only [inp.ptr]
  rw [w₀, w₁] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals region_acc hr

end SolanaLift.CutRun
