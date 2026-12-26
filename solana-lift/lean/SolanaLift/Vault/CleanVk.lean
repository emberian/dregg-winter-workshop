-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanRoots
import SolanaLift.Vault.CleanDispatch
import SolanaLift.Vault.Given

/-!
# The verification key pin in the clean vault

Check 309 binds the decider, the verification key and the vault address to
the vault's stored digest. The hash contract is parameterized by the
runtime's Keccak function.
-/

namespace SolanaLift.Vault.Clean
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit OrderFill RootProof

set_option autoImplicit false
set_option maxRecDepth 6000

/-- Bytes committed by `SSQVVK01` in a settlement. -/
def receiptKeyBytes (g : GuestMem) (r : Nat) : List UInt8 :=
  leB 8 (Kit.word "SSQVVK01") ++ bytesAt g (.ofNat (r + aOwner)) 32 ++
    bytesAt g (.ofNat (r + (aData + 8))) 32 ++ bytesAt g (.ofNat (r + (aData + 136))) 32

private def slicesVk : List (E × E) :=
  [(lit (nameAt 0), 8), (acct 2 + lit aOwner, 32), (acct 2 + lit (aData + 8), 32),
    (acct 2 + lit (aData + 136), 32)]

private def sliceWords (r : Nat) : List (UInt64 × UInt64) :=
  [(.ofNat (nameAt 0), 8), (.ofNat (r + aOwner), 32), (.ofNat (r + (aData + 8)), 32),
    (.ofNat (r + (aData + 136)), 32)]

private theorem slice_words {g u : GuestMem} {r : Nat}
    (P : Points g (table + 8 * 2) (.ofNat r)) (F : Flat g) (f : Found g u)
    (j : Nat) (x : E × E) (y : UInt64 × UInt64)
    (hx : slicesVk[j]? = some x) (hy : (sliceWords r)[j]? = some y) :
    x.1.val u = some y.1 ∧ x.2.val u = some y.2 := by
  have addr : ∀ o, (acct 2 + lit o).val u = some (.ofNat (r + o)) := by
    intro o
    show ((at_ (table + 8 * 2)).val u).bind (fun a => some (a + .ofNat o)) = _
    rw [sees_val f F P.sees, P.val, Option.bind_some, ofNat_add]
  match j, hx, hy with
  | 0, hx, hy => cases hx; cases hy; exact ⟨rfl, rfl⟩
  | 1, hx, hy => cases hx; cases hy; exact ⟨addr aOwner, rfl⟩
  | 2, hx, hy => cases hx; cases hy; exact ⟨addr (aData + 8), rfl⟩
  | 3, hx, hy => cases hx; cases hy; exact ⟨addr (aData + 136), rfl⟩
  | j + 4, hx, _ => simp [slicesVk] at hx

private theorem key_bytes {g u : GuestMem} {r : Nat}
    (lo : input ≤ r) (hi : r < 2 ^ 40) (F : Flat u) (f : Found g u)
    (tag : wd u (nameAt 0) = some (Kit.word "SSQVVK01")) :
    ((sliceWords r).flatMap fun x => bytesAt u x.1 x.2.toNat) = receiptKeyBytes g r := by
  have read : ∀ o, o < 32768 → bytesAt u (.ofNat (r + o)) 32 = bytesAt g (.ofNat (r + o)) 32 := by
    intro o ho
    apply Found.bytes f
    rw [lit_toNat (by omega)]
    omega
  have domain : bytesAt u (.ofNat (nameAt 0)) 8 = leB 8 (Kit.word "SSQVVK01") := by
    rw [bytes_word, wAt_load F tag]
  simp only [sliceWords, List.flatMap_cons, List.flatMap_nil, List.append_nil, UInt64.reduceToNat,
    domain, receiptKeyBytes, List.append_assoc]
  rw [read _ (by decide), read _ (by decide), read _ (by decide)]

/-- The vault reads the pin from its input accounts before either is modified. -/
theorem settled_vk {S : Runtime} {K : List UInt8 → Nat → UInt64}
    {g0 g m : GuestMem} {A L : Nat → Nat} {n d c D l : Nat}
    (T : Tidy S) (H : Hashes S K) (B : Began g0 g c A L D l)
    (r : settle.eval S statements (n + 1) d g = .ok m) :
    ∀ j, j < 4 → wd g (A 1 + (aData + v3VkHash + 8 * j)) = some (K (receiptKeyBytes g (A 2)) j) := by
  obtain ⟨u, h, _⟩ := splitAtChecks r
  have count := counted (r := 300) (N := 7) T checks_quiet B h (by decide) (by decide +kernel)
  subst c
  have v := B.walked.acct_points (i := 1) (by decide)
  have p := B.walked.acct_points (i := 2) (by decide)
  have row : Stm.all (putName 0 "SSQVVK01" :: hash (lit cDigest1) slicesVk ::
      same 309 32 (lit cDigest1) (acct 1) 0 (aData + v3VkHash) ::
      checks.list.drop 13) ∈ checks.atoms := by decide +kernel
  obtain ⟨g₁, g₂, f, F, e⟩ := atoms_held T checks_quiet B.flat h row
  obtain ⟨m₁, e₁, e⟩ := all_ok e
  obtain ⟨m₂, e₂, e⟩ := all_ok e
  obtain ⟨_, e₃, _⟩ := all_cut (l := checks.list.drop 13) (by decide +kernel) e
  obtain ⟨x, hx, tag, k₁⟩ := put_word (p := nameAt 0) (by decide) F e₁
  cases hx
  have f₁ := Found.trans f (show Found g₁ m₁ from ⟨_, by decide +kernel, k₁⟩)
  have k₂ := foot_keeps T _ _ _ _ (show (hash (lit cDigest1) slicesVk).foot = some _ from rfl)
      _ _ k₁.flat e₂
  have f₂ := Found.trans f₁ (show Found m₁ m₂ from ⟨_, by decide +kernel, k₂⟩)
  obtain ⟨m₃, k₃, digest⟩ := hash_ok H k₁.flat (V := sliceWords (A 2)) rfl (by decide)
    (fun j x y hx hy u ku => slice_words p B.flat (Found.trans f₁ (slices_found ku)) j x y hx hy) e₂
  have tag' := (k₃.wd k₁.flat (p := nameAt 0) (by decide) (by decide)).trans tag
  have hi := B.walked.high
  have top := B.walked.walk.top 2 (by decide)
  have lo := B.walked.walk.low 2 (by decide)
  rw [key_bytes (by omega) (by omega) k₃.flat (Found.trans f₁ (slices_found k₃)) tag'] at digest
  intro j hj
  obtain ⟨y, dy, vy⟩ := (same_words e₃).2 j hj
  change m₂.load .b8 (.ofNat cDigest1 + off (.ofNat (0 + 8 * j))) = some y at dy
  rw [Nat.zero_add, off_nat (by omega), digest j hj] at dy
  have off : aData + v3VkHash + 8 * j < 32768 := by simp only [aData, v3VkHash]; omega
  rw [w8, acct, sees_val f₂ B.flat (v.sees_ld .b8 off), v.ld, ofNat_off _ off] at vy
  exact vy.trans dy.symm

section
variable {S : Runtime} {g₀ g : GuestMem} {A L : Nat → Nat} {c D l : Nat}

/-- The instruction's first byte is the word that the dispatch reads. -/
theorem input_tag (F : Flat g₀) (B : Began g₀ g c A L D l) (w : Walks S g₀ g) :
    g₀.load .b1 (.ofNat D) = wd g tagAt := by
  obtain ⟨n, u, tag, runs, byte, kept, final⟩ := w
  obtain ⟨_, _, _, _, _, before, _⟩ := walked F runs
  have data := (kept.wd before.flat (p := dataAt) (by decide) (by decide)).symm.trans B.walked.data
  rw [w1, ixd, ld_at data, off_zero, UInt64.add_zero] at byte
  have := B.walked.low
  have := B.walked.high
  rw [input_same F before (by omega) (by omega)] at byte
  rw [at_val] at final
  exact byte.trans final.symm

private theorem input_roots (F : Flat g₀) (B : Began g₀ g c A L D l)
    {i o : Nat} (hi : i < c) (ho : o < 32000) :
    rootWords g (A i) o = rootWords g₀ (A i) o := by
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.1 hj
  have := B.walked.walk.top i hi
  have := B.walked.walk.low i hi
  have := B.walked.high
  have ad : aData = 88 := rfl
  unfold wd
  rw [input_same F B.kept (by omega) (by omega)]

private theorem input_key (B : Began g₀ g 7 A L D l) :
    receiptKeyBytes g (A 2) = receiptKeyBytes g₀ (A 2) := by
  have := B.walked.walk.top 2 (by decide)
  have := B.walked.walk.low 2 (by decide)
  have := B.walked.high
  have bytes : ∀ o, o < 32768 →
      bytesAt g (.ofNat (A 2 + o)) 32 = bytesAt g₀ (.ofNat (A 2 + o)) 32 := by
    intro o ho
    apply B.kept.bytes
    · rw [lit_toNat (by omega)]
      intro x hx
      cases List.mem_singleton.1 hx
      right
      have : heap + 1200 ≤ input := by decide
      exact Nat.le_trans this (by omega)
    · rw [lit_toNat (by omega)]
      omega
  rw [receiptKeyBytes, receiptKeyBytes, bytes aOwner (by decide),
    bytes (aData + 8) (by decide), bytes (aData + 136) (by decide)]

end

/-- Machine-level settlement, including the opcode, key pin, receipt and
root update at the actual VM input and output addresses. For opcode 3 the
ordinary System and memory contracts also suffice to conclude that dispatch
ended immediately after the handler. -/
theorem accepted_receipt {out : Assembled} {h : SyscallHandler}
    {S : Runtime} {K : List UInt8 → Nat → UInt64} {vm v : VmState} {k : Nat}
    (b : build = .ok out) (hs : Answers h S) (V : Entry vm) (F : Flat vm.mem)
    (T : Tidy' S) (Y : SystemDoes S) (H : Hashes S K)
    (run : Accepts out.prog h k vm v) :
    ∃ g c A L D l, Began vm.mem g c A L D l ∧ Walks S vm.mem g ∧
      (vm.mem.load .b1 (.ofNat D) = some 3 →
        c = 7 ∧ SettledRoots g v.mem A ∧
        rootWords vm.mem (A 2) 168 = rootWords vm.mem (A 1) v3StateRoot ∧
        rootWords v.mem (A 1) v3StateRoot = rootWords vm.mem (A 2) 200 ∧
        rootWords vm.mem (A 2) 168 ≠ rootWords v.mem (A 1) v3StateRoot ∧
        ∀ j, j < 4 → wd vm.mem (A 1 + (aData + v3VkHash + 8 * j)) =
          some (K (receiptKeyBytes vm.mem (A 2)) j)) := by
  obtain ⟨g, c, A, L, D, l, op, m, B, w, t, act, finish⟩ :=
    main_dispatched F (clean_accepted b hs V run)
  refine ⟨g, c, A, L, D, l, B, w, fun code => ?_⟩
  have tag : UInt64.ofNat op = 3 :=
    Option.some.inj (t.symm.trans ((input_tag F B w).symm.trans code))
  cases act with
  | settle r =>
    obtain ⟨rfl, roots⟩ := settled_roots T Y B r
    have final := finish (roots.tag.trans t)
    rw [final, ← input_roots F B (i := 2) (o := 168) (by decide) (by decide),
      ← input_roots F B (i := 1) (o := v3StateRoot) (by decide) (by decide),
      ← input_roots F B (i := 2) (o := 200) (by decide) (by decide)]
    refine ⟨rfl, roots, roots.matched, roots.stored, roots.no_replay.1, fun j hj => ?_⟩
    have pin := settled_vk T.tidy H B r j hj
    have := B.walked.walk.top 1 (by decide)
    have := B.walked.walk.low 1 (by decide)
    have := B.walked.high
    have ad : aData = 88 := rfl
    have vk : v3VkHash = 136 := rfl
    unfold wd at pin
    rw [input_same F B.kept (by omega) (by omega), input_key B] at pin
    exact pin
  | _ => exact absurd tag (by decide)

#assert_std_axioms settled_vk accepted_receipt
end SolanaLift.Vault.Clean
