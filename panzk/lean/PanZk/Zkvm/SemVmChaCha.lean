import PanZk.Zkvm.SemVmRefine
import PanZk.ZkTls.ChaChaPolyEmit
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.SemVmChaCha` — the ChaCha20 block hosted as a block of a `sem_vm` region's rows

`dsig-v2/notes/structure.md` section 4.7. The Lean-emitted ChaCha20 encryption block
(`ChaChaPolyEmit.chacha20EncBlockProg`, 182 words, 168 AND rows, no products) becomes a hosted
circuit (`SOp.block`) once its words are put in input-first order (`chachaPerm`): inputs `0 .. 14`
(key `0..4`, counter and nonce `4, 5`, plaintext `6..14`), round sums `14 .. 174`, ciphertext
`174 .. 182`.

* `chachaBlock_sound`: a satisfying assignment holds at its eight output words the ciphertext
  `chachaOut`: the plaintext xor the RFC 8439 block of its key, counter and nonce
  (`chacha20EncBlock_sound` through the renaming).
* `chachaBlock_reply`: any `(query, reply)` of this circuit that `ReplyOk` allows (in particular
  every one logged by a satisfying lane of any region, `SemVmRefine.log_block_ok`) has that
  ciphertext as its reply.
* `chachaBlock_total`: every input has a satisfying assignment (a padding lane can always be
  filled).

The book `chachaBook` around the block, its lane theorem `chachaLane_block` and the RFC 8439
known-answer teeth are in `PanZk.Zkvm.SemVmChaChaBook`: they run the region compiler or the
circuit in the kernel, which takes more memory than this module, and the record book
(`PanZk.WitnessedCall.RecordBook`) needs only the hosted block. -/

namespace PanZk.Zkvm.SemVmChaCha

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.ZkTls.ChaChaPolyEmit

set_option autoImplicit false

/-! ## 1. The hosted circuit -/

/-- Word `p` of `chacha20EncBlockProg` in the hosted, input-first order. -/
def chachaPerm (p : Nat) : Nat :=
  if p < 6 then p else if p < 166 then p + 8 else if p < 174 then p - 160 else p

/-- The ChaCha20 encryption block with its inputs first. -/
def chachaBlockCircuit : WordCircuit where
  numWords := 182
  inputWords := 14
  outputOffset := 174
  outputWords := 8
  andRows := chacha20EncBlockProg.rows.map (WordAndRow.rename chachaPerm)
  mulRows := []

def chachaBlock : HostedCircuit := ⟨chachaBlockCircuit, rfl⟩

theorem chachaBlockCircuit_sat_iff (w : Nat → BitVec 64) :
    chachaBlockCircuit.Sat w ↔ chacha20EncBlockProg.Sat (w ∘ chachaPerm) := by
  constructor
  · intro h r hr
    exact (WordAndRow.sat_rename _ r w).mp (h.1 _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
  · intro h
    refine ⟨fun r hr => ?_, fun r hr => nomatch hr⟩
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact (WordAndRow.sat_rename _ r' w).mpr (h r' hr')

/-- The ciphertext word `i` of the hosted inputs `ins`: plaintext word `i` xor keystream word
`i` (RFC 8439 block of key `ins 0..4`, counter and nonce `ins 4, 5`). -/
def chachaOut (ins : Nat → BitVec 64) (i : Fin 8) : BitVec 64 :=
  ins (6 + i.val) ^^^ add32Pair (chacha20RoundsBV 10 (chachaInitBV ins) i) (chachaInitBV ins i)

theorem chachaInitBV_congr {f g : Nat → BitVec 64} (h : ∀ k < 6, f k = g k) :
    chachaInitBV f = chachaInitBV g := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => simp [chachaInitBV, chachaInitLin, h 0 (by decide)]
  | 3, _ => simp [chachaInitBV, chachaInitLin, h 1 (by decide)]
  | 4, _ => simp [chachaInitBV, chachaInitLin, h 2 (by decide)]
  | 5, _ => simp [chachaInitBV, chachaInitLin, h 3 (by decide)]
  | 6, _ => simp [chachaInitBV, chachaInitLin, h 4 (by decide)]
  | 7, _ => simp [chachaInitBV, chachaInitLin, h 5 (by decide)]

theorem chachaOut_congr {f g : Nat → BitVec 64} (h : ∀ k < 14, f k = g k) : chachaOut f = chachaOut g := by
  funext i
  unfold chachaOut
  rw [chachaInitBV_congr (fun k hk => h k (by omega)), h (6 + i.val) (by omega)]

private theorem perm_lt6 {p : Nat} (h : p < 6) : chachaPerm p = p := by
  simp [chachaPerm, h]

private theorem perm_out (i : Fin 8) : chachaPerm (174 + i.val) = 174 + i.val := by
  simp only [chachaPerm]
  repeat' split
  all_goals omega

private theorem perm_pt (i : Fin 8) : chachaPerm (166 + i.val) = 6 + i.val := by
  simp only [chachaPerm]
  repeat' split
  all_goals omega

/-- **Soundness of the hosted block.** A satisfying assignment holds the ciphertext of its inputs
at its output words. -/
theorem chachaBlock_sound (w : Nat → BitVec 64) (h : chachaBlockCircuit.Sat w) (i : Fin 8) :
    w (174 + i.val) = chachaOut w i := by
  have hs := chacha20EncBlock_sound (w ∘ chachaPerm) ((chachaBlockCircuit_sat_iff w).mp h) i
  have hinit : chachaInitBV (w ∘ chachaPerm) = chachaInitBV w :=
    chachaInitBV_congr fun k hk => by simp [perm_lt6 hk]
  simp only [Function.comp_apply, perm_out, perm_pt, hinit] at hs
  unfold chachaOut
  rw [← hs, BitVec.xor_comm (w (174 + i.val)), ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- The eight ciphertext words of the hosted inputs `ins`. -/
def chachaOuts (ins : Nat → BitVec 64) : List (BitVec 64) :=
  (List.range 8).map fun j => if h : j < 8 then chachaOut ins ⟨j, h⟩ else 0#64

/-- **A block reply is the ciphertext.** A reply `ReplyOk` allows to the hosted ChaCha20 block on
inputs `ins` is the ciphertext of `ins`. -/
theorem chachaBlock_reply (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (ins : List (BitVec 64)) (r : Reply) (h : ReplyOk heap sponge (.block chachaBlockCircuit ins, r)) :
    r = chachaOuts (fun k => ins.getD k 0#64) := by
  obtain ⟨v, hv, hin, rfl⟩ := h
  unfold chachaOuts
  apply List.map_congr_left
  intro j hj
  have hj8 : j < 8 := List.mem_range.mp hj
  simp only [hj8, ↓reduceDIte]
  exact (chachaBlock_sound v hv ⟨j, hj8⟩).trans (congrFun (chachaOut_congr hin) ⟨j, hj8⟩)

/-- The hosted order back to `chacha20EncBlockProg`'s. -/
def chachaPermInv (j : Nat) : Nat :=
  if j < 6 then j else if j < 14 then j + 160 else if j < 174 then j - 8 else j

theorem chachaPermInv_perm (p : Nat) : chachaPermInv (chachaPerm p) = p := by
  simp only [chachaPerm, chachaPermInv]
  repeat' split
  all_goals omega

/-- **The hosted block is total**: every assignment of its fourteen inputs extends to a
satisfying assignment. So a lane whose inputs are anything (a padding lane's zeros, or what a
disabled lane computes) has its block words. -/
theorem chachaBlock_total (ins : Nat → BitVec 64) : ∃ v, chachaBlockCircuit.Sat v ∧ ∀ j < 14, v j = ins j := by
  obtain ⟨w, hw, hin⟩ := chacha20EncBlockProg_total (fun p => ins (chachaPerm p))
  refine ⟨fun j => w (chachaPermInv j), (chachaBlockCircuit_sat_iff _).mpr ?_, fun j hj => ?_⟩
  · have : ((fun j => w (chachaPermInv j)) ∘ chachaPerm) = w := funext fun p => by simp [chachaPermInv_perm]
    rw [this]; exact hw
  · by_cases h6 : j < 6
    · have hi : chachaPermInv j = j := by simp [chachaPermInv, h6]
      have hp : chachaPerm j = j := by simp [chachaPerm, h6]
      simp only [hi]
      rw [hin j (Or.inl h6), hp]
    · have hi : chachaPermInv j = j + 160 := by simp [chachaPermInv, h6, hj]
      have hp : chachaPerm (j + 160) = j := by
        simp only [chachaPerm]
        repeat' split
        all_goals omega
      simp only [hi]
      rw [hin (j + 160) (Or.inr ⟨by omega, by omega⟩), hp]

end PanZk.Zkvm.SemVmChaCha

#assert_std_axioms PanZk.Zkvm.SemVmChaCha.chachaBlock_sound
#assert_std_axioms PanZk.Zkvm.SemVmChaCha.chachaBlock_reply
#assert_std_axioms PanZk.Zkvm.SemVmChaCha.chachaBlock_total
