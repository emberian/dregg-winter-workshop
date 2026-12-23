-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabBinding
import Dreggference.Evm.DreggFiSpineBridge

/-!
# The `verifyReceipt` call that the vault, the portal and the bridge make

`verifyReceiptInput` (`DreggFiVaultHelpers`) writes the call `verifyReceipt(vk, root, proof)` at `0x1000` from a proof
that lies in the call data. `verifyReceiptInput_run`: for every proof of at most `vaultMaxProofBytes` bytes, the bytes
from `0x1000` are the ABI encoding of that call, the length register holds their count, the return word at
`vaultProofRetBuf` is zero, and memory below `0x1000` is otherwise as it was. So the outbound buffer, which grows with
the proof, never meets the return word or a register.
-/

namespace Dreggference.Evm.ProofCall
open Jaune Dreggference.Evm Dreggference.Evm.EvmDsl Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (upd rd rd_upd_same)
open Dreggference.Evm.P3WideTimes (word word_length rd_upd_apart rd_upd_word)
open Dreggference.Evm.KeccakSlab.Binding (Ev ev_push ev_bin ev_add range)
set_option autoImplicit false

/-- The bytes of `n` rounded up to whole words. -/
def padded (n : Nat) : Nat := 32 * ((n + 31) / 32)

/-- `verifyReceipt(vk, root, proof)` as ABI-encoded call data. -/
def callBytes (vk root : Nat) (proof : List UInt8) : List UInt8 :=
  (word (abiSelectorLeftWord "verifyReceipt(bytes32,bytes32,bytes)").toNat).take 4 ++ word vk ++ word root ++
    word 96 ++ word proof.length ++ proof ++ List.replicate (padded proof.length - proof.length) 0

variable {cd : Bytes} {F : Nat → UInt8}

theorem ev_var {i v : Nat} (hi : i < 128) (h : val F (32 * i) = v) : Ev cd F (getVar i) v :=
  KeccakSlab.Binding.ev_ld (show 32 * i < 2 ^ 256 by omega) h

theorem ev_word (w : Dreggference.Evm.Word) : Ev cd F (pushWord w) w.toNat := by
  have h : pushWord w = pushNat w.toNat := by unfold pushNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [h]; exact ev_push w.isLt

theorem ev_padded {i n : Nat} (hi : i < 128) (h : val F (32 * i) = n) (hn : n ≤ vaultMaxProofBytes) :
    Ev cd F (eAdd (pushNat 132) (eMul (pushNat 32) (eDiv (eAdd (getVar i) (pushNat 31)) (pushNat 32))))
      (132 + padded n) := by
  have hn' : n ≤ 131072 := hn
  have hq : (n + 31) / 32 ≤ 4096 := by omega
  refine ev_add (ev_push (by decide)) (ev_bin (ev_push (by decide))
    (ev_bin (v := (n + 31) / 32) (ev_add (ev_var hi h) (ev_push (by decide)) (by omega))
      (ev_push (by decide)) fun _ => rfl) fun st => ?_) (by unfold padded; omega)
  show some (F, (32 * ((n + 31) / 32)) % 2 ^ 256 :: st) = _
  rw [Nat.mod_eq_of_lt (by omega)]; rfl

theorem store_at {a v : Nat} {d e : EvmStmt} (hd : Ev cd F d a) (he : Ev cd F e v) (st : List Nat) :
    prun cd (mstore d e) (F, st) = some (upd F a (word v), st) := by
  show (prun cd e (F, st)).bind (fun σ => (prun cd d σ).bind _) = _
  rw [he st]; show (prun cd d (F, v :: st)).bind _ = _; rw [hd]; rfl

theorem prun_then {a b : EvmStmt} {σ τ : PS} (h : prun cd a σ = some τ) :
    prun cd (.seq a b) σ = prun cd b τ := by
  show (prun cd a σ).bind (prun cd b) = _
  rw [h]; rfl

theorem range_length (o n : Nat) : (range cd o n).length = n := by simp [range, List.sliceD]

/-- Memory after the writes that lay out the call, `sel` being the word that holds the selector. -/
def body (F : Nat → UInt8) (sel vk root : Nat) (proof : List UInt8) : Nat → UInt8 :=
  upd (upd (upd (upd (upd (upd (upd F 0x1000 (word sel)) 0x1004 (word vk)) 0x1024 (word root)) 0x1044 (word 96))
    0x1064 (word proof.length)) (0x1084 + proof.length) (word 0)) 0x1084 proof

/-- Memory after `verifyReceiptInput`: the call, its byte count, and the cleared return word. -/
def written (F : Nat → UInt8) (sel vk root : Nat) (proof : List UInt8) : Nat → UInt8 :=
  upd (upd (body F sel vk root proof) (32 * 38) (word (132 + padded proof.length))) vaultProofRetBuf (word 0)

theorem padded_le (n : Nat) : n ≤ padded n ∧ padded n < n + 32 := by unfold padded; omega

/-- A register keeps its value under a write at or above `0x1000`. -/
theorem val_low (H : Nat → UInt8) {a i : Nat} (bs : List UInt8) (ha : 0x1000 ≤ a) (hi : i < 128) :
    val (upd H a bs) (32 * i) = val H (32 * i) :=
  val_congr fun k _ h => upd_apart _ _ _ (.inl (by omega))

theorem run_written {sel vk root o n : Nat}
    (hsel : (abiSelectorLeftWord "verifyReceipt(bytes32,bytes32,bytes)").toNat = sel)
    (h32 : val F (32 * 32) = vk) (h33 : val F (32 * 33) = root) (h34 : val F (32 * 34) = o)
    (h37 : val F (32 * 37) = n) (hn : n ≤ vaultMaxProofBytes) (ho : o + 32 < 2 ^ 256) :
    prun cd verifyReceiptInput (F, []) = some (written F sel vk root (range cd (o + 32) n), []) := by
  have hn' : n ≤ 131072 := hn
  unfold written body
  rw [range_length (cd := cd) (o + 32) n]
  generalize e1 : upd F 0x1000 (word sel) = F1
  generalize e2 : upd F1 0x1004 (word vk) = F2
  generalize e3 : upd F2 0x1024 (word root) = F3
  generalize e4 : upd F3 0x1044 (word 96) = F4
  generalize e5 : upd F4 0x1064 (word n) = F5
  generalize e6 : upd F5 (0x1084 + n) (word 0) = F6
  generalize e7 : upd F6 0x1084 (range cd (o + 32) n) = F7
  generalize e8 : upd F7 (32 * 38) (word (132 + padded n)) = F8
  generalize e9 : upd F8 vaultProofRetBuf (word 0) = G
  have k1 : ∀ i, i < 128 → val F1 (32 * i) = val F (32 * i) := fun i hi => by
    rw [← e1]; exact (val_low _ _ (by decide) hi)
  have k2 : ∀ i, i < 128 → val F2 (32 * i) = val F (32 * i) := fun i hi => by
    rw [← e2]; exact (val_low _ _ (by decide) hi).trans (k1 i hi)
  have k3 : ∀ i, i < 128 → val F3 (32 * i) = val F (32 * i) := fun i hi => by
    rw [← e3]; exact (val_low _ _ (by decide) hi).trans (k2 i hi)
  have k4 : ∀ i, i < 128 → val F4 (32 * i) = val F (32 * i) := fun i hi => by
    rw [← e4]; exact (val_low _ _ (by decide) hi).trans (k3 i hi)
  have k5 : ∀ i, i < 128 → val F5 (32 * i) = val F (32 * i) := fun i hi => by
    rw [← e5]; exact (val_low _ _ (by decide) hi).trans (k4 i hi)
  have k6 : ∀ i, i < 128 → val F6 (32 * i) = val F (32 * i) := fun i hi => by
    rw [← e6]; exact (val_low _ _ (by omega) hi).trans (k5 i hi)
  have k7 : ∀ i, i < 128 → val F7 (32 * i) = val F (32 * i) := fun i hi => by
    rw [← e7]; exact (val_low _ _ (by decide) hi).trans (k6 i hi)
  have pc : ∀ {a : Nat}, a < 2 ^ 32 → ∀ H, Ev cd H (pushNat a) a := fun h _ =>
    ev_push (Nat.lt_trans h (by decide))
  have s1 : prun cd (mstore (pushNat 0x1000) (pushWord (abiSelectorLeftWord "verifyReceipt(bytes32,bytes32,bytes)")))
      (F, []) = some (F1, []) := by
    rw [← e1]
    exact store_at (pc (by decide) _) (by rw [← hsel]; exact ev_word _) []
  have s2 : prun cd (mstore (pushNat 0x1004) (getVar 32)) (F1, []) = some (F2, []) := by
    rw [← e2]
    exact store_at (pc (by decide) _) (ev_var (by decide) ((k1 32 (by decide)).trans h32)) []
  have s3 : prun cd (mstore (pushNat 0x1024) (getVar 33)) (F2, []) = some (F3, []) := by
    rw [← e3]
    exact store_at (pc (by decide) _) (ev_var (by decide) ((k2 33 (by decide)).trans h33)) []
  have s4 : prun cd (mstore (pushNat 0x1044) (pushNat 96)) (F3, []) = some (F4, []) := by
    rw [← e4]
    exact store_at (pc (by decide) _) (pc (by decide) _) []
  have s5 : prun cd (mstore (pushNat 0x1064) (getVar 37)) (F4, []) = some (F5, []) := by
    rw [← e5]
    exact store_at (pc (by decide) _) (ev_var (by decide) ((k4 37 (by decide)).trans h37)) []
  have s6 : prun cd (mstore (eAdd (pushNat 0x1084) (getVar 37)) (pushNat 0)) (F5, []) = some (F6, []) := by
    rw [← e6]
    exact store_at (ev_add (pc (by decide) _) (ev_var (by decide) ((k5 37 (by decide)).trans h37)) (by omega))
        (pc (by decide) _) []
  have s7 : prun cd (calldataCopy (pushNat 0x1084) (eAdd (getVar 34) (pushNat 32)) (getVar 37)) (F6, []) =
      some (F7, []) := by
    rw [← e7]
    exact KeccakSlab.Binding.copy (pc (by decide) _)
      (ev_add (ev_var (by decide) ((k6 34 (by decide)).trans h34)) (pc (by decide) _) ho)
      (ev_var (by decide) ((k6 37 (by decide)).trans h37)) []
  have s8 : prun cd (setVar 38 (eAdd (pushNat 132) (eMul (pushNat 32)
      (eDiv (eAdd (getVar 37) (pushNat 31)) (pushNat 32))))) (F7, []) = some (F8, []) := by
    rw [← e8]
    exact store_at (pc (by decide) _) (ev_padded (by decide) ((k7 37 (by decide)).trans h37) hn) []
  have s9 : prun cd (mstore (pushNat vaultProofRetBuf) (pushNat 0)) (F8, []) = some (G, []) := by
    rw [← e9]
    exact store_at (pc (by decide) _) (pc (by decide) _) []
  unfold verifyReceiptInput
  simp only [seqList]
  rw [prun_then s1, prun_then s2, prun_then s3, prun_then s4, prun_then s5, prun_then s6, prun_then s7, prun_then s8]
  exact s9

/-- The bytes from `0x1000` are the call. -/
theorem rd_body (F : Nat → UInt8) (sel vk root : Nat) (proof : List UInt8) :
    rd (body F sel vk root proof) 0x1000 (132 + padded proof.length) =
      (word sel).take 4 ++ word vk ++ word root ++ word 96 ++ word proof.length ++ proof ++
        List.replicate (padded proof.length - proof.length) 0 := by
  have hp := padded_le proof.length
  unfold body
  generalize hF1 : upd F 0x1000 (word sel) = F1
  generalize hF2 : upd F1 0x1004 (word vk) = F2
  generalize hF3 : upd F2 0x1024 (word root) = F3
  generalize hF4 : upd F3 0x1044 (word 96) = F4
  generalize hF5 : upd F4 0x1064 (word proof.length) = F5
  generalize hF6 : upd F5 (0x1084 + proof.length) (word 0) = F6
  have at7 : ∀ a m, a + m ≤ 0x1084 → rd (upd F6 0x1084 proof) a m = rd F5 a m := fun a m h => by
    rw [rd_upd_apart _ _ _ _ _ (.inl h), ← hF6, rd_upd_apart _ _ _ _ _ (.inl (by omega))]
  have e0 : rd (upd F6 0x1084 proof) 0x1000 4 = (word sel).take 4 := by
    rw [at7 _ _ (by decide), ← hF5, rd_upd_apart _ _ _ _ _ (.inl (by decide)), ← hF4,
      rd_upd_apart _ _ _ _ _ (.inl (by decide)), ← hF3, rd_upd_apart _ _ _ _ _ (.inl (by decide)), ← hF2,
      rd_upd_apart _ _ _ _ _ (.inl (by decide)), ← hF1, KeccakSlab.Binding.rd_head _ 0x1000 4 32 (by decide),
      rd_upd_word]
  have e1 : rd (upd F6 0x1084 proof) 0x1004 32 = word vk := by
    rw [at7 _ _ (by decide), ← hF5, rd_upd_apart _ _ _ _ _ (.inl (by decide)), ← hF4,
      rd_upd_apart _ _ _ _ _ (.inl (by decide)), ← hF3, rd_upd_apart _ _ _ _ _ (.inl (by decide)), ← hF2,
      rd_upd_word]
  have e2 : rd (upd F6 0x1084 proof) 0x1024 32 = word root := by
    rw [at7 _ _ (by decide), ← hF5, rd_upd_apart _ _ _ _ _ (.inl (by decide)), ← hF4,
      rd_upd_apart _ _ _ _ _ (.inl (by decide)), ← hF3, rd_upd_word]
  have e3 : rd (upd F6 0x1084 proof) 0x1044 32 = word 96 := by
    rw [at7 _ _ (by decide), ← hF5, rd_upd_apart _ _ _ _ _ (.inl (by decide)), ← hF4, rd_upd_word]
  have e4 : rd (upd F6 0x1084 proof) 0x1064 32 = word proof.length := by
    rw [at7 _ _ (by decide), ← hF5, rd_upd_word]
  have e6 : rd (upd F6 0x1084 proof) (0x1084 + proof.length) (padded proof.length - proof.length) =
      List.replicate (padded proof.length - proof.length) 0 := by
    rw [rd_upd_apart _ _ _ _ _ (.inr (Nat.le_refl _)), ← hF6,
      KeccakSlab.Binding.rd_head _ _ _ 32 (by omega), rd_upd_word,
      show word 0 = List.replicate 32 0 from by decide, List.take_replicate, Nat.min_eq_left (by omega)]
  have parts : ∀ H : Nat → UInt8, rd H 0x1000 (132 + padded proof.length) =
      rd H 0x1000 4 ++ rd H 0x1004 32 ++ rd H 0x1024 32 ++ rd H 0x1044 32 ++ rd H 0x1064 32 ++
        rd H 0x1084 proof.length ++ rd H (0x1084 + proof.length) (padded proof.length - proof.length) := fun H => by
    have h132 : rd H 0x1000 132 =
        rd H 0x1000 4 ++ rd H 0x1004 32 ++ rd H 0x1024 32 ++ rd H 0x1044 32 ++ rd H 0x1064 32 := by
      rw [show (132 : Nat) = 4 + 32 + 32 + 32 + 32 from rfl, rd_split, rd_split, rd_split, rd_split]
    rw [show 132 + padded proof.length = 132 + proof.length + (padded proof.length - proof.length) by omega,
      rd_split, rd_split, h132, show 0x1000 + (132 + proof.length) = 0x1084 + proof.length by omega]
  rw [parts, e0, e1, e2, e3, e4, rd_upd_same, e6]

/-- **The bytes of the call.** With the verifying key's digest, the statements root, the call-data offset of the proof's
length word and that length in registers 32, 33, 34 and 37. -/
theorem verifyReceiptInput_run {vk root o n : Nat}
    (h32 : val F (32 * 32) = vk) (h33 : val F (32 * 33) = root) (h34 : val F (32 * 34) = o)
    (h37 : val F (32 * 37) = n) (hn : n ≤ vaultMaxProofBytes) (ho : o + 32 < 2 ^ 256) :
    ∃ G, prun cd verifyReceiptInput (F, []) = some (G, []) ∧
      rd G 0x1000 (132 + padded n) = callBytes vk root (range cd (o + 32) n) ∧
      val G (32 * 38) = 132 + padded n ∧
      val G vaultProofRetBuf = 0 ∧
      ∀ a, a < 0x1000 → (a < 32 * 38 ∨ 32 * 39 ≤ a) → (a < vaultProofRetBuf ∨ vaultProofRetBuf + 32 ≤ a) →
        G a = F a := by
  have hn' : n ≤ 131072 := hn
  have hp := padded_le n
  have hr := range_length (cd := cd) (o + 32) n
  have hret : vaultProofRetBuf = 0xf00 := rfl
  refine ⟨_, run_written rfl h32 h33 h34 h37 hn ho, ?_⟩
  unfold callBytes
  generalize (abiSelectorLeftWord "verifyReceipt(bytes32,bytes32,bytes)").toNat = sel
  generalize range cd (o + 32) n = proof at hr ⊢
  subst hr
  unfold written
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rd_upd_apart _ _ _ _ _ (.inr (by rw [word_length]; omega)),
      rd_upd_apart _ _ _ _ _ (.inr (by rw [word_length]; omega))]
    exact rd_body F sel vk root proof
  · rw [val_congr (F := upd (body F sel vk root proof) (32 * 38) (word (132 + padded proof.length)))
      fun k _ h => upd_apart _ _ _ (.inl (by omega))]
    exact val_word _ _ (by omega)
  · exact val_word _ _ (by decide)
  · intro a ha h38 hrb
    unfold body
    rw [upd_apart _ _ _ (by rw [word_length]; exact hrb), upd_apart _ _ _ (by rw [word_length]; omega),
      upd_apart _ _ _ (.inl (by omega)), upd_apart _ _ _ (.inl (by omega)), upd_apart _ _ _ (.inl (by omega)),
      upd_apart _ _ _ (.inl (by omega)), upd_apart _ _ _ (.inl (by omega)), upd_apart _ _ _ (.inl (by omega)),
      upd_apart _ _ _ (.inl ha)]

#assert_std_axioms verifyReceiptInput_run

end Dreggference.Evm.ProofCall
