-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3ExitProgram

/-!
# What the ExitP gates say

Every table that satisfies the ExitP gates for a full-withdrawal statement
carries a valid vault spend for it (`valid`, stated with
`PanZk.Pool.Pool5JoinSplitEvm.ValidPool5JoinSplitEvm`, the relation the S03
JoinSplit proves): a real note under the public root worth the public amount,
its nullifier at its leaf index, a zero-value dummy under the same key whose
nullifier uses the index word `2^63`, and empty outputs. Nothing below
evaluates the graph. The proof reads the gates directly:

* `Sat.rounds`: the chi rows of each port give its Keccak permutation
  (`Sat.keccak`, `Sat.turbo`).
* `frame_eval`, `stmt_limb`: an initial-state row fixes a lane to the limb of
  the padded preimage whose words are the literals, the table words and the
  statement's projections (`projections_lit_bit` reads those out of the
  request).
* `node_limb`, `Sat.select`, `Sat.indexBits`, `Sat.path`: each level's 17
  lanes are the padded node message whose children are byte-shifted lanes,
  the two masks select the child the level below produced, and the 32
  position products form the leaf index whose base-4 digits are the
  positions.

`sound_withdrawal` joins `valid` to `P3ExitProgram.sound`.
-/
namespace Dreggference.Evm.P3ExitValid
set_option autoImplicit false
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabKeccak Dsig.Compiler.SlabGadgets
open PanZk.Pool.Pool5JoinSplitEvm PanZk.Pool.Pool5Spend PanZk.Pool.PoolSpend
open PanZk.Keccak.Keccak256Slab
open Dreggference.Evm.P3ExitGraph
open Dreggference.Evm.P3S03Graph (termsXor_move)

/-! ## Rows -/

theorem bLin_const (i : Nat) : (bLin 0 i).constWord = 0#64 := by
  simp [bLin, thetaLin, colLin, SlabLin.xor, SlabLin.shift]

theorem bAt_eval (w : Nat → BitVec 64) (src : Nat → Nat) (i : Nat) :
    (bAt src i).eval w = rhoPiLimb (fun j => w (src j)) i := by
  have h := bLin_eval (w ∘ src) 0 i
  rw [eval_eq, bLin_const, BitVec.zero_xor] at h
  simp only [Function.comp_apply, Nat.zero_add] at h
  rw [eval_eq]
  show 0#64 ^^^ termsXor w ((bLin 0 i).terms.map fun t => (src t.1, t.2)) = _
  rw [BitVec.zero_xor, termsXor_move, ← h]

theorem roundRow_sat_iff (w : Nat → BitVec 64) (p r j : Nat) :
    (roundRow p r j).Sat w ↔
      w (lane p (r + 1) j) = keccakRoundBV (rcAt p r) (fun i => w (lane p r i)) j := by
  unfold SlabAndRow.Sat roundRow keccakRoundBV
  simp only [eval_not, eval_xor, eval_word, eval_const, bAt_eval]
  exact chi_alg _ _ _ _

theorem xor_solve (a b c : BitVec 64) : a ^^^ b = c ↔ a = c ^^^ b := by
  constructor
  · intro h; rw [← h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · intro h; rw [h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem eqRow_sat_iff (w : Nat → BitVec 64) (x : Nat) (l : SlabLin) :
    (eqRow x l).Sat w ↔ w x = l.eval w := by
  unfold SlabAndRow.Sat eqRow
  rw [eval_const, eval_word, BitVec.allOnes_and, BitVec.xor_eq_zero_iff]

theorem limbRow_none (k : Nat → BitVec 64) (w : Nat → BitVec 64) (x : Nat) (l : SlabLin) :
    (limbRow k x l none).Sat w ↔ w x = l.eval w := eqRow_sat_iff w x l

theorem limbRow_some (k : Nat → BitVec 64) (w : Nat → BitVec 64) (x : Nat) (l : SlabLin) (s : Nat) :
    (limbRow k x l (some s)).Sat w ↔ w x = (k s ^^^ projLit s) ^^^ l.eval w := by
  show (BitVec.allOnes 64 &&& _) ^^^ _ = 0#64 ↔ _
  rw [BitVec.allOnes_and, BitVec.xor_eq_zero_iff, eval_eq, eval_eq, eval_eq]
  show (l.constWord ^^^ projLit s) ^^^ termsXor w [(x, .id)] = k s ^^^ termsXor w l.terms ↔ _
  rw [termsXor_cons, termsXor_nil, BitVec.xor_zero, eval_id]
  constructor
  · intro h
    rw [BitVec.xor_comm, xor_solve] at h
    rw [h]
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor]
    cases (k s).getLsbD i <;> cases (projLit s).getLsbD i <;> cases l.constWord.getLsbD i <;>
      cases (termsXor w l.terms).getLsbD i <;> rfl
  · intro h
    rw [h]
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor]
    cases (k s).getLsbD i <;> cases (projLit s).getLsbD i <;> cases l.constWord.getLsbD i <;>
      cases (termsXor w l.terms).getLsbD i <;> rfl

/-! ## Frames -/

/-- XOR of the table words a message word lists. -/
def xorAll (w : Nat → BitVec 64) (m : List Nat) : BitVec 64 := m.foldr (fun x acc => w x ^^^ acc) 0#64

theorem shlOp_xor (k : Nat) (a b : BitVec 64) :
    (shlOp k).eval (a ^^^ b) = (shlOp k).eval a ^^^ (shlOp k).eval b := by
  unfold shlOp
  split
  · rfl
  · simp only [SlabShiftOp.eval]
    split
    · simp
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor]
      by_cases hc : i < k % 256 <;> simp [hc, hi]

theorem shrOp_xor (k : Nat) (a b : BitVec 64) :
    (shrOp k).eval (a ^^^ b) = (shrOp k).eval a ^^^ (shrOp k).eval b := by
  unfold shrOp
  simp only [SlabShiftOp.eval]
  split
  · simp
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

theorem termsXor_map_op (w : Nat → BitVec 64) (op : SlabShiftOp)
    (hop : ∀ a b, op.eval (a ^^^ b) = op.eval a ^^^ op.eval b) :
    ∀ m : List Nat, termsXor w (m.map (·, op)) = op.eval (xorAll w m)
  | [] => by
    have h := hop 0#64 0#64
    rw [BitVec.xor_self] at h
    rw [List.map_nil, termsXor_nil, show xorAll w [] = 0#64 from rfl]
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_xor] at this
    revert this
    cases (op.eval 0#64).getLsbD i <;> simp
  | x :: m => by
    rw [List.map_cons, termsXor_cons, termsXor_map_op w op hop m,
      show xorAll w (x :: m) = w x ^^^ xorAll w m from rfl, hop]

theorem fieldWord_eq (w : Nat → BitVec 64) (j p : Nat) (m : List Nat) :
    termsXor w ((if j = p / 8 then m.map (·, shlOp (8 * (p % 8))) else []) ++
      (if p % 8 ≠ 0 ∧ j = p / 8 + 1 then m.map (·, shrOp (64 - 8 * (p % 8))) else [])) =
    termsXor (fun _ => xorAll w m) (wordTerms j p 0) := by
  unfold wordTerms
  rw [termsXor_append, termsXor_append]
  congr 1
  · split
    · rw [termsXor_map_op w _ (shlOp_xor _), termsXor_cons, termsXor_nil, BitVec.xor_zero]
    · rfl
  · split
    · rw [termsXor_map_op w _ (shrOp_xor _), termsXor_cons, termsXor_nil, BitVec.xor_zero]
    · rfl

theorem fieldTerms_bit (w : Nat → BitVec 64) (j i : Nat) (hi : i < 64) :
    ∀ (ms : List (List Nat)) (p : Nat),
      (termsXor w (fieldTerms j p ms)).getLsbD i =
        (decide (8 * p ≤ 64 * j + i) && wordsBit (ms.map (xorAll w)) (64 * j + i - 8 * p))
  | [], p => by simp [fieldTerms, termsXor_nil, wordsBit]
  | m :: ms, p => by
    simp only [fieldTerms, List.map_cons, wordsBit]
    rw [termsXor_append, BitVec.getLsbD_xor, fieldWord_eq,
      wordTerms_bit _ j p 0 i hi, fieldTerms_bit w j i hi ms (p + 8)]
    by_cases h1 : 8 * p ≤ 64 * j + i
    · by_cases h2 : 64 * j + i - 8 * p < 64
      · have h3 : 8 * p ≤ 64 * j + i ∧ 64 * j + i < 8 * p + 64 := by omega
        have h4 : ¬ 8 * (p + 8) ≤ 64 * j + i := by omega
        rw [decide_eq_true h3, decide_eq_false h4, decide_eq_true h1, ite_eq_left h2]
        simp
      · have h3 : ¬ (8 * p ≤ 64 * j + i ∧ 64 * j + i < 8 * p + 64) := by omega
        have h4 : 8 * (p + 8) ≤ 64 * j + i := by omega
        have e : 64 * j + i - 8 * (p + 8) = 64 * j + i - 8 * p - 64 := by omega
        rw [decide_eq_false h3, decide_eq_true h4, decide_eq_true h1, ite_eq_right h2, e]
        simp
    · have h3 : ¬ (8 * p ≤ 64 * j + i ∧ 64 * j + i < 8 * p + 64) := by omega
      have h4 : ¬ 8 * (p + 8) ≤ 64 * j + i := by omega
      rw [decide_eq_false h3, decide_eq_false h4, decide_eq_false h1]
      simp

theorem wordsBit_zipWith : ∀ (A B : List (BitVec 64)), A.length = B.length → ∀ c,
    wordsBit (List.zipWith (· ^^^ ·) A B) c = (wordsBit A c ^^ wordsBit B c)
  | [], [], _, c => by simp [wordsBit]
  | a :: A, b :: B, h, c => by
    simp only [List.zipWith_cons_cons, wordsBit]
    split
    · exact BitVec.getLsbD_xor
    · exact wordsBit_zipWith A B (by simpa using h) _

/-- **A frame limb is the limb of the padded message whose words are the
literals XORed with the table words.** -/
theorem frame_eval (w : Nat → BitVec 64) (pfx : List UInt8) (L : List (BitVec 64))
    (V : List (List Nat)) (d : UInt8) (j : Nat) (hl : V.length = L.length) :
    (frame pfx L V d j).eval w =
      limbOfBytes (padAt (pfx ++ (List.zipWith (· ^^^ ·) L (V.map (xorAll w))).flatMap le8) d
        (k256Last (pfx.length + 8 * L.length))) j := by
  rw [eval_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  show (limbOfBytes (padAt (pfx ++ L.flatMap le8) d _) j ^^^
    termsXor w (fieldTerms j pfx.length V)).getLsbD i = _
  have hz : (List.zipWith (· ^^^ ·) L (V.map (xorAll w))).length = L.length := by
    simp [hl]
  rw [BitVec.getLsbD_xor, fieldTerms_bit w j i hi, limbOfBytes_bit _ _ _ hi,
    limbOfBytes_bit _ _ _ hi, blockBit_padAt_msg pfx (List.zipWith (· ^^^ ·) L (V.map (xorAll w))),
    hz, blockBit_padAt_msg pfx L, wordsBit_zipWith L _ (by simp [hl])]
  cases decide (8 * pfx.length ≤ 64 * j + i) <;> simp

/-! ## The permutations -/

def ports : List Nat := [18, 19, 16, 17] ++ List.range 16 ++ [20, 21, 22, 23]

theorem roundList_mem {p r : Nat} (hp : p ∈ ports) (hr : r < roundsOf p) : (p, r) ∈ roundList := by
  unfold roundList
  exact List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩⟩

theorem round_gate_mem (k : Nat → BitVec 64) {p r j : Nat} (hp : p ∈ ports) (hr : r < roundsOf p)
    (hj : j < 25) : (lane p r j, roundRow p r j) ∈ gates k := by
  unfold gates roundGates
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨(p, r), roundList_mem hp hr,
    List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩)

/-- The first `n` rounds of port `p`. -/
def roundsAt (p n : Nat) (v : Nat → BitVec 64) : Nat → BitVec 64 :=
  (List.range n).foldl (fun st t => keccakRoundBV (rcAt p t) st) v

variable {pub : List (BitVec 64)} {table : Nat → BitVec 64}

theorem Sat.rounds (h : Sat pub table) {p : Nat} (hp : p ∈ ports) :
    ∀ n, n ≤ roundsOf p → ∀ j, j < 25 →
      table (lane p n j) = roundsAt p n (fun i => table (lane p 0 i)) j
  | 0, _, _, _ => rfl
  | n + 1, hn, j, hj => by
    have step := (roundRow_sat_iff table p n j).1
      (h.2 (lane p n j, roundRow p n j) (round_gate_mem _ hp (by omega) hj))
    rw [step]
    unfold roundsAt
    rw [List.range_succ, List.foldl_append]
    exact keccakRoundBV_congr _ (fun i hi => Sat.rounds h hp n (by omega) i hi) j

theorem Sat.keccak (h : Sat pub table) {p : Nat} (hp : p ∈ ports) (hs : short p = false)
    (j : Nat) (hj : j < 25) : table (lane p 24 j) = keccakF (fun i => table (lane p 0 i)) j := by
  have e : roundsOf p = 24 := by simp [roundsOf, hs]
  rw [Sat.rounds h hp 24 (by omega) j hj]
  have f : (fun st t => keccakRoundBV (rcAt p t) st) = (fun st k => keccakRoundBV (rcF k) st) := by
    funext st t
    simp only [rcAt, hs, Bool.false_eq_true, ite_false, Nat.zero_add]
  unfold roundsAt keccakF keccakFRounds
  rw [f]

theorem Sat.turbo (h : Sat pub table) {p : Nat} (hp : p ∈ ports) (hs : short p = true)
    (j : Nat) (hj : j < 25) : table (lane p 12 j) = keccakP12 (fun i => table (lane p 0 i)) j := by
  have e : roundsOf p = 12 := by simp [roundsOf, hs]
  rw [Sat.rounds h hp 12 (by omega) j hj]
  have f : (fun st t => keccakRoundBV (rcAt p t) st) = (fun st k => keccakRoundBV (rc12 k) st) := by
    funext st t
    simp only [rcAt, hs, ite_true]
    rfl
  unfold roundsAt keccakP12 keccakRounds
  rw [f]

/-! ## Ordinary rows -/

theorem ordinary_gate_mem (k : Nat → BitVec 64) {r : SlabAndRow} {i : Nat}
    (hi : (ordinary k)[i]? = some r) : (ordinaryAt + i, r) ∈ gates k := by
  unfold gates
  exact List.mem_append_right _ (List.mem_map.2 ⟨(r, i), List.mk_mem_zipIdx_iff_getElem?.2 hi, rfl⟩)

theorem Sat.row (h : Sat pub table) {r : SlabAndRow} (hr : r ∈ ordinary (projections pub)) :
    r.Sat table := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  exact h.2 (ordinaryAt + i, r) (ordinary_gate_mem _ hi)

theorem Sat.absorbRow (h : Sat pub table) {p : Nat} {f : Nat → SlabLin} {slot : Nat → Option Nat}
    (hsub : ∀ r ∈ absorb (projections pub) p f slot, r ∈ ordinary (projections pub))
    (j : Nat) (hj : j < 25) : (limbRow (projections pub) (lane p 0 j) (f j) (slot j)).Sat table :=
  Sat.row h (hsub _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))

/-- An absorb row without a projection: the word is its limb. -/
theorem Sat.plain (h : Sat pub table) {p : Nat} {f : Nat → SlabLin}
    (hsub : ∀ r ∈ absorb (projections pub) p f (fun _ => none), r ∈ ordinary (projections pub))
    (j : Nat) (hj : j < 25) : table (lane p 0 j) = (f j).eval table :=
  (limbRow_none _ _ _ _).1 (Sat.absorbRow h hsub j hj)

theorem Sat.level (h : Sat pub table) {l : Nat} (hl : l < 16) {r : SlabAndRow} (hr : r ∈ levelRows l) :
    r.Sat table :=
  Sat.row h (by
    unfold ordinary
    simp only [List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨l, hl, hr⟩)))))))))

theorem Sat.out (h : Sat pub table) {r : SlabAndRow} (hr : r ∈ outRows (projections pub)) :
    r.Sat table :=
  Sat.row h (by unfold ordinary; simp only [List.mem_append, hr, true_or, or_true])

/-! ## Padded blocks -/

theorem limbOfBytes_zero {f : Nat → UInt8} {j : Nat} (h : ∀ t, t < 8 → f (8 * j + t) = 0) :
    limbOfBytes f j = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [limbOfBytes_bit _ _ _ hi]
  unfold blockBit
  rw [show (64 * j + i) / 8 = 8 * j + i / 8 by omega, h _ (by omega)]
  simp

theorem byteAt_ge : ∀ (M : List UInt8) (p : Nat), M.length ≤ p → byteAt M p = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: M, p + 1, h => byteAt_ge M p (by simp at h; omega)

/-- Past the rate, a one-block padded message is zero. -/
theorem padBlock_high {M : List UInt8} (hM : M.length < 136) (d : UInt8) {j : Nat} (hj : 17 ≤ j) :
    limbOfBytes (padBlockByte M d) j = 0#64 :=
  limbOfBytes_zero fun t _ => by
    unfold padBlockByte
    rw [byteAt_ge M _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    decide

/-- A one-block `TurboSHAKE256` port: if its first state is the padded block
of `M`, its last state is `turboShakeOut M 31`. -/
theorem Sat.turboOut (h : Sat pub table) {p : Nat} (hp : p ∈ ports) (hs : short p = true)
    {M : List UInt8} (hM : M.length < 136)
    (hin : ∀ j, j < 17 → table (lane p 0 j) = limbOfBytes (padBlockByte M 31) j)
    (hcap : ∀ j, 17 ≤ j → j < 25 → table (lane p 0 j) = 0#64) :
    ∀ i, i < 25 → table (lane p 12 i) = turboShakeOut M 31 i := by
  intro i hi
  rw [Sat.turbo h hp hs i hi]
  unfold turboShakeOut keccakP12
  refine keccakRounds_congr (fun j hj => ?_) 12 i hi
  by_cases hj17 : j < 17
  · exact hin j hj17
  · rw [hcap j (by omega) hj, padBlock_high hM 31 (by omega)]

theorem spongeState_one (P : Nat → UInt8) :
    spongeState P 1 = keccakFRounds 24 (absorbLimbs (fun _ => 0#64) P 0) := rfl

theorem spongeState_two (P : Nat → UInt8) :
    spongeState P 2 = keccakFRounds 24 (absorbLimbs (spongeState P 1) P 1) := rfl

theorem absorb_first {P : Nat → UInt8} {s : Nat → BitVec 64}
    (hin : ∀ j, j < 17 → s j = limbOfBytes P j) (hcap : ∀ j, 17 ≤ j → j < 25 → s j = 0#64) :
    ∀ j, j < 25 → s j = absorbLimbs (fun _ => 0#64) P 0 j := by
  intro j hj
  unfold absorbLimbs
  by_cases hj17 : j < 17
  · rw [ite_eq_left hj17, hin j hj17, show 17 * 0 + j = j by omega]
    exact (BitVec.zero_xor).symm
  · rw [ite_eq_right hj17, hcap j (by omega) hj]

/-- A one-block `KECCAK256` port: its first four output lanes are the digest. -/
theorem Sat.keccakOut (h : Sat pub table) {p : Nat} (hp : p ∈ ports) (hs : short p = false)
    {M : List UInt8} (hM : M.length < 136)
    (hin : ∀ j, j < 17 → table (lane p 0 j) = limbOfBytes (k256Pad M) j)
    (hcap : ∀ j, 17 ≤ j → j < 25 → table (lane p 0 j) = 0#64) :
    (List.range 4).map (fun i => table (lane p 24 i)) = keccak256Words M := by
  have hb : k256Blocks M.length = 1 := by unfold k256Blocks; omega
  have hl : k256Last M.length = 135 := by unfold k256Last; omega
  have st : ∀ i, i < 25 → table (lane p 24 i) = spongeState (k256Pad M) 1 i := by
    intro i hi
    rw [Sat.keccak h hp hs i hi, spongeState_one]
    unfold keccakF
    exact keccakFRounds_congr (absorb_first hin hcap) 24 i hi
  unfold keccak256Words
  rw [hb]
  simp only [List.map, List.range, List.range.loop]
  rw [st 0 (by decide), st 1 (by decide), st 2 (by decide), st 3 (by decide)]

/-- A two-block `KECCAK256` message absorbed by ports `p` and `q`. -/
theorem Sat.keccakTwo (h : Sat pub table) {p q : Nat} (hp : p ∈ ports) (hq : q ∈ ports)
    (hs : short p = false) (hs' : short q = false) {M : List UInt8} (hM1 : 136 ≤ M.length)
    (hM2 : M.length < 272)
    (hin : ∀ j, j < 17 → table (lane p 0 j) = limbOfBytes (k256Pad M) j)
    (hcap : ∀ j, 17 ≤ j → j < 25 → table (lane p 0 j) = 0#64)
    (hin' : ∀ j, j < 17 → table (lane q 0 j) = table (lane p 24 j) ^^^ limbOfBytes (k256Pad M) (17 + j))
    (hcap' : ∀ j, 17 ≤ j → j < 25 → table (lane q 0 j) = table (lane p 24 j)) :
    (List.range 4).map (fun i => table (lane q 24 i)) = keccak256Words M := by
  have hb : k256Blocks M.length = 2 := by unfold k256Blocks; omega
  have st1 : ∀ i, i < 25 → table (lane p 24 i) = spongeState (k256Pad M) 1 i := by
    intro i hi
    rw [Sat.keccak h hp hs i hi, spongeState_one]
    unfold keccakF
    exact keccakFRounds_congr (absorb_first hin hcap) 24 i hi
  have st : ∀ i, i < 25 → table (lane q 24 i) = spongeState (k256Pad M) 2 i := by
    intro i hi
    rw [Sat.keccak h hq hs' i hi, spongeState_two]
    unfold keccakF
    refine keccakFRounds_congr (fun j hj => ?_) 24 i hi
    unfold absorbLimbs
    by_cases hj17 : j < 17
    · rw [ite_eq_left hj17, hin' j hj17, st1 j hj, show 17 * 1 + j = 17 + j by omega]
    · rw [ite_eq_right hj17, hcap' j (by omega) hj, st1 j hj]
  unfold keccak256Words
  rw [hb]
  simp only [List.map, List.range, List.range.loop]
  rw [st 0 (by decide), st 1 (by decide), st 2 (by decide), st 3 (by decide)]

/-! ## Bits of byte strings and word strings -/

theorem wordsBit_ge : ∀ (ws : List (BitVec 64)) (c : Nat), 64 * ws.length ≤ c → wordsBit ws c = false
  | [], _, _ => rfl
  | w :: ws, c, h => by
    simp only [wordsBit, List.length_cons] at h ⊢
    rw [ite_eq_right (by omega)]
    exact wordsBit_ge ws _ (by omega)

/-- Words after `A` contribute from bit `64 |A|` on. -/
theorem wordsBit_append : ∀ (A B : List (BitVec 64)) (c : Nat),
    wordsBit (A ++ B) c = (wordsBit A c ^^ (decide (64 * A.length ≤ c) && wordsBit B (c - 64 * A.length)))
  | [], B, c => by simp [wordsBit]
  | a :: A, B, c => by
    simp only [List.cons_append, wordsBit, List.length_cons]
    by_cases hc : c < 64
    · rw [ite_eq_left hc, ite_eq_left hc, decide_eq_false (by omega)]
      simp
    · rw [ite_eq_right hc, ite_eq_right hc, wordsBit_append A B (c - 64)]
      have e : c - 64 - 64 * A.length = c - 64 * (A.length + 1) := by omega
      by_cases h2 : 64 * (A.length + 1) ≤ c
      · rw [decide_eq_true (by omega : 64 * A.length ≤ c - 64), decide_eq_true h2, e]
      · rw [decide_eq_false (by omega : ¬ 64 * A.length ≤ c - 64), decide_eq_false h2]
        simp

theorem wordsBit_word (ws : List (BitVec 64)) (i b : Nat) (hb : b < 64) :
    wordsBit ws (64 * i + b) = (ws.getD i 0#64).getLsbD b := by
  induction ws generalizing i with
  | nil => simp [wordsBit]
  | cons w ws ih =>
    cases i with
    | zero => simp [wordsBit, hb]
    | succ i =>
      simp only [wordsBit, List.getD_cons_succ]
      rw [ite_eq_right (by omega), show 64 * (i + 1) + b - 64 = 64 * i + b by omega, ih]

theorem blockBit_append (A B : List UInt8) (n : Nat) :
    blockBit (byteAt (A ++ B)) n =
      (blockBit (byteAt A) n ^^ (decide (8 * A.length ≤ n) && blockBit (byteAt B) (n - 8 * A.length))) := by
  unfold blockBit
  rw [byteAt_append]
  by_cases h : n / 8 < A.length
  · rw [ite_eq_left h, decide_eq_false (by omega)]
    simp
  · rw [ite_eq_right h, byteAt_ge A _ (by omega), decide_eq_true (by omega),
      show (n - 8 * A.length) / 8 = n / 8 - A.length by omega,
      show (n - 8 * A.length) % 8 = n % 8 by omega]
    simp

theorem blockBit_words (ws : List (BitVec 64)) (n : Nat) :
    blockBit (byteAt (ws.flatMap le8)) n = wordsBit ws n := by
  unfold blockBit
  rw [bytes_bit ws (n / 8) (n % 8) (Nat.mod_lt _ (by decide))]
  congr 1
  omega

theorem blockBit_zeros (k n : Nat) : blockBit (byteAt (List.replicate k 0)) n = false := by
  unfold blockBit
  induction k generalizing n with
  | zero => simp [byteAt]
  | succ k ih =>
    rw [List.replicate_succ]
    rcases Nat.lt_or_ge n 8 with h | h
    · rw [show n / 8 = 0 by omega]
      simp [byteAt]
    · have := ih (n - 8)
      rw [show n / 8 = (n - 8) / 8 + 1 by omega]
      simpa [byteAt, show (n - 8) % 8 = n % 8 by omega] using this

/-! ## Statement projections -/

/-- The projection bytes in the shape `projBytes` gives them. -/
def projCanon (amt scope rest : List (BitVec 64)) : List UInt8 :=
  List.replicate 7 0 ++ amt.flatMap le8 ++ List.replicate 8 0 ++ scope.flatMap le8 ++ [31] ++
    rest.flatMap le8

theorem projCanon_bit (amt scope rest : List (BitVec 64)) (ha : amt.length = 2)
    (hs : scope.length = 4) (n : Nat) :
    blockBit (byteAt (projCanon amt scope rest)) n =
      ((decide (56 ≤ n) && wordsBit amt (n - 56)) ^^ (decide (248 ≤ n) && wordsBit scope (n - 248)) ^^
        (decide (504 ≤ n) && blockBit (byteAt [31]) (n - 504)) ^^
        (decide (512 ≤ n) && wordsBit rest (n - 512))) := by
  unfold projCanon
  simp only [blockBit_append, blockBit_words, blockBit_zeros, List.length_append,
    List.length_replicate, flatMap_le8_length, ha, hs, List.length_cons, List.length_nil]
  rw [show n - 8 * (7 + 8 * 2 + 8 + 8 * 4 + 1) = n - 512 by omega,
    show n - 8 * (7 + 8 * 2 + 8 + 8 * 4) = n - 504 by omega,
    show n - 8 * (7 + 8 * 2 + 8) = n - 248 by omega, show n - 8 * 7 = n - 56 by omega]
  by_cases h1 : 56 ≤ n <;> by_cases h2 : 248 ≤ n <;> by_cases h3 : 504 ≤ n <;>
    by_cases h4 : 512 ≤ n <;> simp [h1, h2, h3, h4]

theorem projBytes_zero :
    projBytes (List.replicate 44 0#64) =
      projCanon (List.replicate 2 0#64) (List.replicate 4 0#64) (List.replicate 12 0#64) := by
  simp [projBytes, projCanon]

theorem projBytes_stmt (scope root nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset recipient memoHash :
      List (BitVec 64)) (v : Nat)
    (h1 : scope.length = 4) (h2 : root.length = 4) (h3 : nf0.length = 4) (h4 : nf1.length = 4)
    (h5 : cmOut0.length = 4) (h6 : cmOut1.length = 4) (h7 : cmOut2.length = 4)
    (h8 : pubAsset.length = 4) :
    projBytes (mkEvmJsPubIo scope root nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset (u256OfU128Words v)
      recipient memoHash) = projCanon (u128BeWords v) scope (root ++ nf0 ++ nf1) := by
  unfold projBytes projCanon mkEvmJsPubIo u256OfU128Words
  simp only [List.append_assoc]
  rw [List.take_left' h1, List.drop_left' h1]
  have e12 : (root ++ (nf0 ++ (nf1 ++ (cmOut0 ++ (cmOut1 ++ (cmOut2 ++ (pubAsset ++
      ([0#64, 0#64] ++ (u128BeWords v ++ (recipient ++ memoHash)))))))))).take 12 = root ++ (nf0 ++ nf1) := by
    rw [← List.append_assoc nf0, ← List.append_assoc root, List.take_left']
    simp [h2, h3, h4]
  have e34 : (scope ++ (root ++ (nf0 ++ (nf1 ++ (cmOut0 ++ (cmOut1 ++ (cmOut2 ++ (pubAsset ++
      ([0#64, 0#64] ++ (u128BeWords v ++ (recipient ++ memoHash))))))))))).drop 34 =
      u128BeWords v ++ (recipient ++ memoHash) := by
    simp [List.drop_append, List.drop_eq_nil_of_le, h1, h2, h3, h4, h5, h6, h7, h8]
  rw [e12, e34, List.take_left' (by simp [u128BeWords])]

/-- Bit `i` of projection `s` without its literal part. -/
theorem projections_lit_bit (amt scope rest : List (BitVec 64)) (ha : amt.length = 2)
    (hs : scope.length = 4) {pub : List (BitVec 64)} (hp : projBytes pub = projCanon amt scope rest)
    (s i : Nat) (hi : i < 64) :
    (projections pub s ^^^ projLit s).getLsbD i =
      ((decide (56 ≤ 64 * s + i) && wordsBit amt (64 * s + i - 56)) ^^
        (decide (248 ≤ 64 * s + i) && wordsBit scope (64 * s + i - 248)) ^^
        (decide (512 ≤ 64 * s + i) && wordsBit rest (64 * s + i - 512))) := by
  unfold projLit projections
  rw [BitVec.getLsbD_xor, limbOfBytes_bit _ _ _ hi, limbOfBytes_bit _ _ _ hi, hp, projBytes_zero,
    projCanon_bit _ _ _ ha hs, projCanon_bit _ _ _ (by simp) (by simp)]
  simp only [wordsBit_zeros, Bool.and_false, Bool.xor_false, Bool.false_xor]
  cases decide (56 ≤ 64 * s + i) <;> cases decide (248 ≤ 64 * s + i) <;>
    cases decide (504 ≤ 64 * s + i) <;> cases decide (512 ≤ 64 * s + i) <;> simp <;>
    cases blockBit (byteAt [31]) (64 * s + i - 504) <;> simp

/-- Projections 8 to 19 are the root and the two nullifiers, word for word. -/
theorem projections_out (amt scope rest : List (BitVec 64)) (ha : amt.length = 2)
    (hs : scope.length = 4) {pub : List (BitVec 64)} (hp : projBytes pub = projCanon amt scope rest)
    (i : Nat) : projections pub (8 + i) = rest.getD i 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  unfold projections
  rw [limbOfBytes_bit _ _ _ hb, hp, projCanon_bit _ _ _ ha hs,
    wordsBit_ge amt _ (by rw [ha]; omega), wordsBit_ge scope _ (by rw [hs]; omega),
    show 64 * (8 + i) + b - 512 = 64 * i + b by omega, wordsBit_word _ _ _ hb,
    decide_eq_true (by omega : 512 ≤ 64 * (8 + i) + b)]
  have : blockBit (byteAt [31]) (64 * (8 + i) + b - 504) = false := by
    unfold blockBit
    rw [byteAt_ge [31] _ (by simp; omega)]
    simp
  rw [this]
  simp

/-! ## Statement parts of a frame -/

/-- XOR of word strings. -/
abbrev zx (A B : List (BitVec 64)) : List (BitVec 64) := List.zipWith (· ^^^ ·) A B

/-- Adding statement words `S` to a message moves limb `j` by `K` when `K`'s
bits are the bits `S` puts there. -/
theorem stmt_limb (pfx : List UInt8) (A S : List (BitVec 64)) (d : UInt8) (last j : Nat)
    (K : BitVec 64) (hl : A.length = S.length)
    (hK : ∀ i, i < 64 → K.getLsbD i =
      (decide (8 * pfx.length ≤ 64 * j + i) && wordsBit S (64 * j + i - 8 * pfx.length))) :
    K ^^^ limbOfBytes (padAt (pfx ++ A.flatMap le8) d last) j =
      limbOfBytes (padAt (pfx ++ (zx A S).flatMap le8) d last) j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hz : (zx A S).length = A.length := by simp [hl]
  rw [BitVec.getLsbD_xor, hK i hi, limbOfBytes_bit _ _ _ hi, limbOfBytes_bit _ _ _ hi,
    blockBit_padAt_msg pfx (zx A S), hz, blockBit_padAt_msg pfx A, wordsBit_zipWith A S hl]
  cases decide (8 * pfx.length ≤ 64 * j + i) <;> simp <;>
    cases wordsBit S (64 * j + i - 8 * pfx.length) <;> simp

/-! ## Initial states -/

theorem padAt_135 (M : List UInt8) (d : UInt8) : padAt M d 135 = padBlockByte M d := rfl

theorem eval_cons_id (w : Nat → BitVec 64) (c : BitVec 64) (x : Nat) (ts : List (Nat × SlabShiftOp)) :
    (⟨c, (x, .id) :: ts⟩ : SlabLin).eval w = w x ^^^ (⟨c, ts⟩ : SlabLin).eval w := by
  rw [eval_eq, eval_eq]
  show c ^^^ termsXor w ((x, .id) :: ts) = w x ^^^ (c ^^^ termsXor w ts)
  rw [termsXor_cons, eval_id, ← BitVec.xor_assoc, BitVec.xor_comm c, BitVec.xor_assoc]

theorem frame_const (pfx : List UInt8) (L : List (BitVec 64)) (V : List (List Nat)) (d : UInt8)
    (j : Nat) : (⟨(frame pfx L V d j).constWord, (frame pfx L V d j).terms⟩ : SlabLin) =
      frame pfx L V d j := rfl

/-- The first block of a framed message whose limb `j` carries projection
`slot j` of the statement: the first state is the padded block of the literals,
the table words and the statement words `S`. -/
theorem Sat.first (h : Sat pub table) {p : Nat} {pfx : List UInt8} {L S : List (BitVec 64)}
    {V : List (List Nat)} {d : UInt8} {slot : Nat → Option Nat}
    (hsub : ∀ r ∈ absorb (projections pub) p (firstBlock (frame pfx L V d)) slot,
      r ∈ ordinary (projections pub))
    (hl : V.length = L.length) (hS : S.length = L.length)
    (hslot : ∀ j s, slot j = some s → ∀ i, i < 64 → (projections pub s ^^^ projLit s).getLsbD i =
      (decide (8 * pfx.length ≤ 64 * j + i) && wordsBit S (64 * j + i - 8 * pfx.length)))
    (hnone : ∀ j, slot j = none → ∀ i, i < 64 →
      (decide (8 * pfx.length ≤ 64 * j + i) && wordsBit S (64 * j + i - 8 * pfx.length)) = false)
    (hcap : ∀ j, 17 ≤ j → slot j = none) :
    (∀ j, j < 17 → table (lane p 0 j) = limbOfBytes (padAt (pfx ++
      (zx (zx L (V.map (xorAll table))) S).flatMap le8) d (k256Last (pfx.length + 8 * L.length))) j) ∧
    (∀ j, 17 ≤ j → j < 25 → table (lane p 0 j) = 0#64) := by
  have hz : (zx L (V.map (xorAll table))).length = S.length := by simp [hl, hS]
  refine ⟨fun j hj => ?_, fun j hj hj' => ?_⟩
  · have row := Sat.absorbRow h hsub j (by omega)
    have fe := frame_eval table pfx L V d j hl
    simp only [firstBlock, ite_eq_left hj] at row
    cases e : slot j with
    | none =>
      rw [e, limbRow_none, fe] at row
      rw [row, ← stmt_limb pfx _ S d _ j 0#64 hz (fun i hi => by rw [hnone j e i hi]; simp),
        BitVec.zero_xor]
    | some s =>
      rw [e, limbRow_some, fe] at row
      rw [row, stmt_limb pfx _ S d _ j _ hz (hslot j s e)]
  · have row := Sat.absorbRow h hsub j hj'
    simp only [firstBlock, ite_eq_right (show ¬ j < 17 by omega), hcap j hj] at row
    rw [limbRow_none] at row
    exact row

/-- The second block of a two-block message absorbed after port `p0`. -/
theorem Sat.second (h : Sat pub table) {p0 p : Nat} {pfx : List UInt8} {L S : List (BitVec 64)}
    {V : List (List Nat)} {d : UInt8}
    (hsub : ∀ r ∈ absorb (projections pub) p (secondBlock p0 (frame pfx L V d)) (fun _ => none),
      r ∈ ordinary (projections pub))
    (hl : V.length = L.length) (hS : S.length = L.length)
    (hnone : ∀ j, 17 ≤ j → ∀ i, i < 64 →
      (decide (8 * pfx.length ≤ 64 * j + i) && wordsBit S (64 * j + i - 8 * pfx.length)) = false) :
    (∀ j, j < 17 → table (lane p 0 j) = table (lane p0 24 j) ^^^ limbOfBytes (padAt (pfx ++
      (zx (zx L (V.map (xorAll table))) S).flatMap le8) d (k256Last (pfx.length + 8 * L.length))) (17 + j)) ∧
    (∀ j, 17 ≤ j → j < 25 → table (lane p 0 j) = table (lane p0 24 j)) := by
  have hz : (zx L (V.map (xorAll table))).length = S.length := by simp [hl, hS]
  refine ⟨fun j hj => ?_, fun j hj hj' => ?_⟩
  · have row := Sat.plain h hsub j (by omega)
    simp only [secondBlock, ite_eq_left hj] at row
    rw [eval_cons_id, frame_const, frame_eval table pfx L V d (17 + j) hl] at row
    rw [row, ← stmt_limb pfx _ S d _ (17 + j) 0#64 hz
      (fun i hi => by rw [hnone (17 + j) (by omega) i hi]; simp), BitVec.zero_xor]
  · have row := Sat.plain h hsub j hj'
    simp only [secondBlock, ite_eq_right (show ¬ j < 17 by omega)] at row
    rw [row, eval_word]

/-! ## Message words -/

theorem words_xor (w : Nat → BitVec 64) (a n : Nat) :
    (words a n).map (xorAll w) = (List.range n).map fun i => w (a + i) := by
  unfold words
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  show w (a + i) ^^^ 0#64 = _
  exact BitVec.xor_zero

theorem digest_xor (w : Nat → BitVec 64) (p : Nat) :
    (digest p).map (xorAll w) = (List.range 4).map fun i => w (lane p (roundsOf p) i) := by
  unfold digest
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  show w _ ^^^ 0#64 = _
  exact BitVec.xor_zero

theorem empty_xor (w : Nat → BitVec 64) (n : Nat) :
    (List.replicate n ([] : List Nat)).map (xorAll w) = List.replicate n 0#64 := by
  simp [xorAll]

/-! ## Path levels -/

/-- Child word `t` of level `l`: bytes `7 + 8 t ..< 15 + 8 t` of the node message. -/
def cv (w : Nat → BitVec 64) (l t : Nat) : BitVec 64 :=
  (w (32 * l + t) >>> 56) ^^^ (w (32 * l + t + 1) <<< 8)

theorem lin_eval (w : Nat → BitVec 64) (ts : List (Nat × SlabShiftOp)) :
    (lin ts).eval w = termsXor w ts := by
  rw [eval_eq]
  exact BitVec.zero_xor

theorem child_terms (w : Nat → BitVec 64) (l t : Nat) : termsXor w (child l t) = cv w l t := by
  unfold child cv
  rw [termsXor_cons, termsXor_cons, termsXor_nil, BitVec.xor_zero, eval_srl _ _ (by decide),
    eval_sll _ _ (by decide)]
  rfl

theorem mask_cases {x : BitVec 64} (h : x = x.sshiftRight 63) :
    x = 0#64 ∨ x = BitVec.allOnes 64 := by
  have bit : ∀ i, i < 64 → x.getLsbD i = x.msb := by
    intro i hi
    have e : x.getLsbD i = (x.sshiftRight 63).getLsbD i := congrArg (·.getLsbD i) h
    rw [e, BitVec.getLsbD_sshiftRight]
    by_cases i0 : i = 0
    · subst i0
      simp [BitVec.msb_eq_getLsbD_last]
    · simp [show ¬ 64 ≤ i by omega, show ¬ 63 + i < 64 by omega]
  cases hm : x.msb
  · left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [bit i hi, hm]
    simp
  · right
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [bit i hi, hm, BitVec.getLsbD_allOnes]
    simp [hi]

theorem and_row {w : Nat → BitVec 64} {a b c : SlabLin} (h : (⟨a, b, c⟩ : SlabAndRow).Sat w) :
    c.eval w = a.eval w &&& b.eval w := by
  unfold SlabAndRow.Sat at h
  exact ((BitVec.xor_eq_zero_iff).1 h).symm

theorem xor3 {P A b : BitVec 64} (h : P ^^^ (A ^^^ b) = 0#64) : b = A ^^^ P := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at this ⊢
  revert this
  cases P.getLsbD i <;> cases A.getLsbD i <;> cases b.getLsbD i <;> simp

theorem sel {m : BitVec 64} (hm : m = 0#64 ∨ m = BitVec.allOnes 64) (x y : BitVec 64) :
    x ^^^ (m &&& (x ^^^ y)) = if m = BitVec.allOnes 64 then y else x := by
  rcases hm with rfl | rfl
  · rw [ite_eq_right (by decide), BitVec.zero_and, BitVec.xor_zero]
  · rw [ite_eq_left rfl, BitVec.allOnes_and, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Position of level `l` in its node: one bit per mask. -/
def posOf (w : Nat → BitVec 64) (l : Nat) : Nat :=
  (if w (cellAt l 0) = BitVec.allOnes 64 then 1 else 0) +
    2 * (if w (cellAt l 2) = BitVec.allOnes 64 then 1 else 0)

section level
variable (h : Sat pub table) {l : Nat} (hl : l < 16)
include h hl

theorem Sat.levelRow {r : SlabAndRow} (hr : r ∈ levelRows l) : r.Sat table := Sat.level h hl hr

theorem Sat.maskBits (b : Nat) (hb : b < 2) :
    (table (cellAt l (2 * b)) = 0#64 ∨ table (cellAt l (2 * b)) = BitVec.allOnes 64) ∧
      table (cellAt l (2 * b + 1)) = table (cellAt l (2 * b)) &&& (1#64 <<< (2 * l + b)) := by
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · have r0 := Sat.levelRow h hl (r := eqRow (cellAt l 0) (SlabLin.shift (cellAt l 0) (.sar 63)))
      (by unfold levelRows; simp)
    have r1 := Sat.levelRow h hl (r := ⟨SlabLin.word (cellAt l 0), SlabLin.const (1#64 <<< (2 * l)),
      SlabLin.word (cellAt l 1)⟩) (by unfold levelRows; simp)
    rw [eqRow_sat_iff, eval_shift] at r0
    have r1 := and_row r1
    rw [eval_word, eval_word, eval_const] at r1
    exact ⟨mask_cases r0, r1⟩
  · have r0 := Sat.levelRow h hl (r := eqRow (cellAt l 2) (SlabLin.shift (cellAt l 2) (.sar 63)))
      (by unfold levelRows; simp)
    have r1 := Sat.levelRow h hl (r := ⟨SlabLin.word (cellAt l 2), SlabLin.const (1#64 <<< (2 * l + 1)),
      SlabLin.word (cellAt l 3)⟩) (by unfold levelRows; simp)
    rw [eqRow_sat_iff, eval_shift] at r0
    have r1 := and_row r1
    rw [eval_word, eval_word, eval_const] at r1
    exact ⟨mask_cases r0, r1⟩

theorem Sat.select {k : Nat} (hk : k < 4) :
    table (below l k) = cv table l (4 * posOf table l + k) := by
  have mem : ∀ r ∈ [
      (⟨SlabLin.word (cellAt l 0), lin (child l k ++ child l (k + 4)),
        SlabLin.word (cellAt l (4 + 2 * k))⟩ : SlabAndRow),
      ⟨SlabLin.word (cellAt l 0), lin (child l (k + 8) ++ child l (k + 12)),
        SlabLin.word (cellAt l (5 + 2 * k))⟩,
      ⟨SlabLin.word (cellAt l 2), lin (child l k ++ [(cellAt l (4 + 2 * k), .id)] ++ child l (k + 8) ++
        [(cellAt l (5 + 2 * k), .id)]),
        lin (child l k ++ [(cellAt l (4 + 2 * k), .id)] ++ [(below l k, .id)])⟩], r ∈ levelRows l := by
    intro r hr
    unfold levelRows
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, hr⟩)))
  have rA := and_row (Sat.levelRow h hl (mem _ List.mem_cons_self))
  have rB := and_row (Sat.levelRow h hl (mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have rC := Sat.levelRow h hl
    (mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  unfold SlabAndRow.Sat at rC
  simp only [lin_eval, eval_word, termsXor_append, child_terms, termsXor_cons, termsXor_nil,
    eval_id, BitVec.xor_zero] at rA rB rC
  have m0 := (Sat.maskBits h hl 0 (by decide)).1
  have m1 := (Sat.maskBits h hl 1 (by decide)).1
  simp only [Nat.mul_zero, Nat.mul_one] at m0 m1
  have e := xor3 rC
  rw [BitVec.xor_assoc (cv table l k ^^^ table (cellAt l (4 + 2 * k))), sel m1, rA, rB, sel m0,
    sel m0] at e
  rw [e]
  unfold posOf
  rcases m0 with e0 | e0 <;> rcases m1 with e1 | e1 <;>
    simp only [e0, e1, show (0#64 = BitVec.allOnes 64) = False by decide, ite_true, ite_false]
  · rw [show 4 * (0 + 2 * 0) + k = k by omega]
  · rw [show 4 * (0 + 2 * 1) + k = k + 8 by omega]
  · rw [show 4 * (1 + 2 * 0) + k = k + 4 by omega]
  · rw [show 4 * (1 + 2 * 1) + k = k + 12 by omega]

end level

/-! ## Node messages -/

theorem padAt_bit (M : List UInt8) (d : UInt8) (last n : Nat) :
    blockBit (padAt M d last) n = (blockBit (byteAt M) n ^^
      (decide (n / 8 = M.length) && d.toNat.testBit (n % 8)) ^^
      (decide (n / 8 = last) && (0x80 : UInt8).toNat.testBit (n % 8))) := by
  unfold blockBit padAt
  simp only [UInt8.toNat_xor, Nat.testBit_xor]
  by_cases h1 : n / 8 = M.length <;> by_cases h2 : n / 8 = last
  · rw [ite_eq_left h1, ite_eq_left h2, decide_eq_true h1, decide_eq_true h2]; simp
  · rw [ite_eq_left h1, ite_eq_right h2, decide_eq_true h1, decide_eq_false h2]; simp
  · rw [ite_eq_right h1, ite_eq_left h2, decide_eq_false h1, decide_eq_true h2]; simp
  · rw [ite_eq_right h1, ite_eq_right h2, decide_eq_false h1, decide_eq_false h2]; simp

theorem blockBit_short (A : List UInt8) {n : Nat} (h : 8 * A.length ≤ n) : blockBit (byteAt A) n = false := by
  unfold blockBit
  rw [byteAt_ge A _ (by omega)]
  simp

theorem low56 (i : Nat) (hi : i < 56) : (0x00ffffffffffffff#64).getLsbD i = true := by
  rw [BitVec.getLsbD_ofNat, show (0x00ffffffffffffff : Nat) = 2 ^ 56 - 1 by decide,
    Nat.testBit_two_pow_sub_one]
  simp [hi, show i < 64 by omega]

/-- The 17 node lanes are the padded node message whose children are the
byte-shifted lanes, given the tag and the closing `0x81` byte. -/
theorem node_limb (w : Nat → BitVec 64) (l j : Nat) (hj : j < 17)
    (h4 : w (32 * l) &&& 0x00ffffffffffffff#64 = limbOfBytes (byteAt drgqn5kTag) 0)
    (h5 : w (32 * l + 16) &&& 0xff00000000000000#64 = 0x8100000000000000#64) :
    limbOfBytes (k256Pad (drgqn5kTag ++ ((List.range 16).map (cv w l)).flatMap le8)) j =
      w (32 * l + j) := by
  have hlen : (drgqn5kTag ++ ((List.range 16).map (cv w l)).flatMap le8).length = 135 := by
    rw [List.length_append, flatMap_le8_length]
    simp [drgqn5kTag]
  have hlast : k256Pad (drgqn5kTag ++ ((List.range 16).map (cv w l)).flatMap le8) =
      padAt (drgqn5kTag ++ ((List.range 16).map (cv w l)).flatMap le8) 1 135 := by
    unfold k256Pad; rw [hlen]; rfl
  have ht : drgqn5kTag.length = 7 := rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [limbOfBytes_bit _ _ _ hi, hlast, padAt_bit, hlen, blockBit_append, blockBit_words, ht]
  by_cases hA : j = 0 ∧ i < 56
  · obtain ⟨rfl, hi56⟩ := hA
    have b := congrArg (·.getLsbD i) h4
    simp only [BitVec.getLsbD_and, low56 i hi56, Bool.and_true, limbOfBytes_bit _ _ _ hi] at b
    rw [decide_eq_false (by omega : ¬ 8 * 7 ≤ 64 * 0 + i),
      decide_eq_false (by omega : ¬ (64 * 0 + i) / 8 = 135)]
    simp [b]
  by_cases hC : j = 16 ∧ 56 ≤ i
  · obtain ⟨rfl, hi56⟩ := hC
    rw [blockBit_short _ (by rw [ht]; omega), wordsBit_ge _ _ (by simp; omega),
      decide_eq_true (by omega : (64 * 16 + i) / 8 = 135)]
    have b := congrArg (·.getLsbD i) h5
    simp only [BitVec.getLsbD_and] at b
    generalize (w (32 * l + 16)).getLsbD i = x at b ⊢
    rcases (show i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert b <;> revert x <;> decide
  · have hn : 56 ≤ 64 * j + i := by omega
    have hp : (64 * j + i) / 8 ≠ 135 := by omega
    rw [blockBit_short _ (by rw [ht]; omega), decide_eq_true (by omega : 8 * 7 ≤ 64 * j + i),
      decide_eq_false hp]
    simp only [Bool.false_xor, Bool.true_and, Bool.false_and, Bool.xor_false]
    by_cases hi56 : 56 ≤ i
    · rw [show 64 * j + i - 56 = 64 * j + (i - 56) by omega, wordsBit_word _ _ _ (by omega)]
      have : ((List.range 16).map (cv w l)).getD j 0#64 = cv w l j := by
        simp [List.getD_eq_getElem?_getD, show j < 16 by omega]
      rw [this]
      unfold cv
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        show 56 + (i - 56) = i by omega]
      simp [show i - 56 < 8 by omega]
    · rw [show 64 * j + i - 56 = 64 * (j - 1) + (i + 8) by omega, wordsBit_word _ _ _ (by omega)]
      have : ((List.range 16).map (cv w l)).getD (j - 1) 0#64 = cv w l (j - 1) := by
        simp [List.getD_eq_getElem?_getD, show j - 1 < 16 by omega]
      rw [this]
      unfold cv
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_of_ge _ (56 + (i + 8)) (by omega), show 32 * l + (j - 1) + 1 = 32 * l + j by omega,
        show i + 8 - 8 = i by omega]
      simp [show i + 8 < 64 by omega]

/-! ## The index word -/

theorem xorAll_append (w : Nat → BitVec 64) (A B : List Nat) :
    xorAll w (A ++ B) = xorAll w A ^^^ xorAll w B := by
  induction A with
  | nil => exact (BitVec.zero_xor).symm
  | cons a A ih =>
    show w a ^^^ xorAll w (A ++ B) = (w a ^^^ xorAll w A) ^^^ xorAll w B
    rw [ih, BitVec.xor_assoc]

theorem one_shift_bit (s n : Nat) (hs : s < 64) (hn : n < 64) :
    (1#64 <<< s).getLsbD n = decide (n = s) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases h : n = s
  · subst h; simp [hn]
  · by_cases h2 : n < s
    · simp [h, h2]
    · rw [BitVec.getLsbD_one]; simp [h, h2, hn]; omega

theorem index_bits (w : Nat → BitVec 64)
    (hp : ∀ l, l < 16 → w (cellAt l 1) = w (cellAt l 0) &&& (1#64 <<< (2 * l)) ∧
      w (cellAt l 3) = w (cellAt l 2) &&& (1#64 <<< (2 * l + 1))) :
    ∀ k, k ≤ 16 → ∀ n, n < 64 →
      (xorAll w ((List.range k).flatMap fun l => [cellAt l 1, cellAt l 3])).getLsbD n =
        (decide (n < 2 * k) && (w (cellAt (n / 2) (2 * (n % 2)))).getLsbD n)
  | 0, _, n, _ => by simp [xorAll]
  | k + 1, hk, n, hn => by
    rw [List.range_succ, List.flatMap_append, xorAll_append, BitVec.getLsbD_xor,
      index_bits w hp k (by omega) n hn, List.flatMap_singleton]
    rw [show xorAll w [cellAt k 1, cellAt k 3] = w (cellAt k 1) ^^^ (w (cellAt k 3) ^^^ 0#64) from rfl]
    obtain ⟨e1, e3⟩ := hp k (by omega)
    rw [e1, e3, BitVec.xor_zero, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and,
      one_shift_bit _ _ (by omega) hn, one_shift_bit _ _ (by omega) hn]
    by_cases h1 : n < 2 * k
    · simp [h1, show n < 2 * (k + 1) by omega, show n ≠ 2 * k by omega, show n ≠ 2 * k + 1 by omega]
    · by_cases h2 : n = 2 * k
      · subst h2
        simp [show 2 * k < 2 * (k + 1) by omega, show 2 * k / 2 = k by omega,
          show 2 * k % 2 = 0 by omega]
      · by_cases h3 : n = 2 * k + 1
        · subst h3
          simp [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega,
            show ¬ 2 * k + 1 < 2 * k by omega, show 2 * k + 1 < 2 * (k + 1) by omega]
        · simp [h1, h2, h3, show ¬ n < 2 * (k + 1) by omega]

/-- The withdrawn note's leaf index: the XOR of the 32 position-bit products. -/
def leafIndex (w : Nat → BitVec 64) : BitVec 64 := xorAll w indexWord

theorem mask_bit {x : BitVec 64} (h : x = 0#64 ∨ x = BitVec.allOnes 64) (n : Nat) (hn : n < 64) :
    x.getLsbD n = decide (x = BitVec.allOnes 64) := by
  rcases h with rfl | rfl
  · simp only [BitVec.getLsbD_zero]; decide
  · rw [BitVec.getLsbD_allOnes]; simp [hn]

theorem Sat.indexBits (h : Sat pub table) :
    (leafIndex table).toNat < 2 ^ 32 ∧ ∀ l, l < 16 →
      (leafIndex table).toNat / 2 ^ (2 * l) % 4 = posOf table l := by
  have hp : ∀ l, l < 16 → table (cellAt l 1) = table (cellAt l 0) &&& (1#64 <<< (2 * l)) ∧
      table (cellAt l 3) = table (cellAt l 2) &&& (1#64 <<< (2 * l + 1)) := fun l hl =>
    ⟨(Sat.maskBits h hl 0 (by decide)).2, (Sat.maskBits h hl 1 (by decide)).2⟩
  have bits := index_bits table hp 16 (by decide)
  have hb : ∀ n, n < 64 → (leafIndex table).getLsbD n =
      (decide (n < 32) && (table (cellAt (n / 2) (2 * (n % 2)))).getLsbD n) := bits
  refine ⟨?_, fun l hl => ?_⟩
  · have e : (leafIndex table).toNat = (leafIndex table).toNat % 2 ^ 32 := by
      apply Nat.eq_of_testBit_eq
      intro n
      rw [Nat.testBit_mod_two_pow]
      by_cases hn : n < 32
      · simp [hn]
      · rw [decide_eq_false hn, Bool.false_and]
        by_cases h64 : n < 64
        · have := hb n h64
          simp only [BitVec.getLsbD, decide_eq_false hn, Bool.false_and] at this
          exact this
        · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _)
            (Nat.pow_le_pow_right (n := 2) (by decide) (show 64 ≤ n by omega)))
    rw [e]
    exact Nat.mod_lt _ (by decide)
  · have m0 := (Sat.maskBits h hl 0 (by decide)).1
    have m1 := (Sat.maskBits h hl 1 (by decide)).1
    simp only [Nat.mul_zero, Nat.mul_one] at m0 m1
    refine digit4_of_two_bits (leafIndex table) l (posOf table l) ?_ (by omega) ?_ ?_
    · unfold posOf; split <;> split <;> omega
    · rw [hb _ (by omega), decide_eq_true (by omega), Bool.true_and,
        show 2 * l / 2 = l by omega, show 2 * (2 * l % 2) = 0 by omega, mask_bit m0 _ (by omega)]
      unfold posOf; split <;> split <;> simp_all
    · rw [hb _ (by omega), decide_eq_true (by omega), Bool.true_and,
        show (2 * l + 1) / 2 = l by omega, show 2 * ((2 * l + 1) % 2) = 2 by omega,
        mask_bit m1 _ (by omega)]
      unfold posOf; split <;> split <;> simp_all

/-! ## The path -/

/-- The four words entering level `t`: the real note for `t = 0`, else the
node of level `t - 1`. -/
def curL (w : Nat → BitVec 64) (t : Nat) : List (BitVec 64) := (List.range 4).map fun k => w (below t k)

/-- Child `q` of the node at level `l`. -/
def quad (w : Nat → BitVec 64) (l q : Nat) : List (BitVec 64) :=
  [cv w l (4 * q), cv w l (4 * q + 1), cv w l (4 * q + 2), cv w l (4 * q + 3)]

theorem lane_level {l j : Nat} (hl : l < 16) : lane l 0 j = 32 * l + j := by
  simp [lane, state, show l < 22 by omega, hl]

theorem level_port {l : Nat} (hl : l < 16) : l ∈ ports := by
  unfold ports
  simp only [List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil]
  omega

theorem Sat.node (h : Sat pub table) {l : Nat} (hl : l < 16) :
    curL table (l + 1) = evmQuadNode (quad table l 0) (quad table l 1) (quad table l 2) (quad table l 3) := by
  have h4 := and_row (Sat.level h hl (r := ⟨SlabLin.word (32 * l), SlabLin.const 0x00ffffffffffffff#64,
    SlabLin.const (limbOfBytes (byteAt drgqn5kTag) 0)⟩) (by unfold levelRows; simp))
  have h5 := and_row (Sat.level h hl (r := ⟨SlabLin.word (32 * l + 16),
    SlabLin.const 0xff00000000000000#64, SlabLin.const 0x8100000000000000#64⟩)
    (by unfold levelRows; simp))
  rw [eval_word, eval_const, eval_const] at h4 h5
  have hk := Sat.keccakOut h (level_port hl) (by simp [short]; omega)
    (M := drgqn5kTag ++ ((List.range 16).map (cv table l)).flatMap le8)
    (by rw [List.length_append, flatMap_le8_length]; simp [drgqn5kTag])
    (fun j hj => by rw [lane_level hl, node_limb table l j hj h4.symm h5.symm])
    (fun j hj hj' => by
      have r := (eqRow_sat_iff _ _ _).1 (Sat.level h hl (r := eqRow (32 * l + j) SlabLin.zero) (by
        unfold levelRows
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.2 ⟨j, List.mem_range'_1.2 ⟨hj, by omega⟩, rfl⟩))))
      rw [lane_level hl, r]
      rfl)
  have e : curL table (l + 1) = (List.range 4).map (fun i => table (lane l 24 i)) := by
    unfold curL below
    simp
  rw [e, hk]
  rfl

theorem quad_cur (h : Sat pub table) {l : Nat} (hl : l < 16) :
    curL table l = quad table l (posOf table l) := by
  have s0 := Sat.select h hl (k := 0) (by decide)
  have s1 := Sat.select h hl (k := 1) (by decide)
  have s2 := Sat.select h hl (k := 2) (by decide)
  have s3 := Sat.select h hl (k := 3) (by decide)
  rw [Nat.add_zero] at s0
  show [table (below l 0), table (below l 1), table (below l 2), table (below l 3)] = _
  rw [s0, s1, s2, s3]
  rfl

theorem posOf_lt (w : Nat → BitVec 64) (l : Nat) : posOf w l < 4 := by
  unfold posOf; split <;> split <;> omega

theorem Sat.step (h : Sat pub table) {l : Nat} (hl : l < 16) :
    ∃ s : PanZk.Pool.PoolSpend.QuadStep, PanZk.Pool.PoolSpend.StepWF s ∧
      curL table (l + 1) = evmClimb s (curL table l) ∧
      (leafIndex table).toNat / 2 ^ (2 * l) % 4 = s.1 := by
  have hn := Sat.node h hl
  have hc := quad_cur h hl
  have hd := (Sat.indexBits h).2 l hl
  have hp := posOf_lt table l
  rcases (show posOf table l = 0 ∨ posOf table l = 1 ∨ posOf table l = 2 ∨ posOf table l = 3 by omega)
    with e | e | e | e <;> rw [e] at hc hd
  · exact ⟨(0, quad table l 1, quad table l 2, quad table l 3), ⟨by simp, rfl, rfl, rfl⟩,
      by rw [hn, hc]; rfl, hd⟩
  · exact ⟨(1, quad table l 0, quad table l 2, quad table l 3), ⟨by simp, rfl, rfl, rfl⟩,
      by rw [hn, hc]; rfl, hd⟩
  · exact ⟨(2, quad table l 0, quad table l 1, quad table l 3), ⟨by simp, rfl, rfl, rfl⟩,
      by rw [hn, hc]; rfl, hd⟩
  · exact ⟨(3, quad table l 0, quad table l 1, quad table l 2), ⟨by simp, rfl, rfl, rfl⟩,
      by rw [hn, hc]; rfl, hd⟩

theorem Sat.path (h : Sat pub table) :
    ∀ t, t ≤ 16 → ∃ ps : List PanZk.Pool.PoolSpend.QuadStep, ps.length = t ∧
      (∀ s ∈ ps, PanZk.Pool.PoolSpend.StepWF s) ∧ curL table t = evmPathRoot ps (curL table 0) ∧
      (leafIndex table).toNat % 2 ^ (2 * t) = PanZk.Pool.PoolSpend.pathIdx ps 0
  | 0, _ => by
    refine ⟨[], rfl, fun _ h => by simp at h, rfl, ?_⟩
    rw [show 2 * 0 = 0 from rfl, Nat.pow_zero, Nat.mod_one]
    rfl
  | t + 1, ht => by
    obtain ⟨ps, hlen, hwf, hcur, hmod⟩ := Sat.path h t (by omega)
    obtain ⟨s, hs, hstep, hdig⟩ := Sat.step h (l := t) (by omega)
    refine ⟨s :: ps, by simp [hlen], ?_, hstep.trans (congrArg (evmClimb s) hcur), ?_⟩
    · intro s' hs'
      rcases List.mem_cons.1 hs' with rfl | hs'
      · exact hs
      · exact hwf s' hs'
    · rw [pathIdx_cons_zero, hlen, four_pow_eq_two_pow, ← hmod, ← hdig]
      exact mod_next_four_pow _ t

/-! ## Hash blocks -/

theorem zx_length (A B : List (BitVec 64)) (h : A.length = B.length) : (zx A B).length = A.length := by
  simp [h]

theorem zx_zero_left : ∀ (n : Nat) (B : List (BitVec 64)), B.length = n →
    zx (List.replicate n 0#64) B = B
  | 0, [], _ => rfl
  | n + 1, b :: B, h => by
    show (0#64 ^^^ b) :: zx (List.replicate n 0#64) B = b :: B
    rw [BitVec.zero_xor, zx_zero_left n B (by simpa using h)]

theorem zx_zero_right : ∀ (n : Nat) (A : List (BitVec 64)), A.length = n →
    zx A (List.replicate n 0#64) = A
  | 0, [], _ => rfl
  | n + 1, a :: A, h => by
    show (a ^^^ 0#64) :: zx A (List.replicate n 0#64) = a :: A
    rw [BitVec.xor_zero, zx_zero_right n A (by simpa using h)]

theorem zx_append (A B C D : List (BitVec 64)) (h : A.length = C.length) :
    zx (A ++ B) (C ++ D) = zx A C ++ zx B D :=
  List.zipWith_append h

/-- A one-block `TurboSHAKE256` port fed by a frame: its digest is `hash32Lo`
of the frame's message. -/
theorem Sat.turboDigest (h : Sat pub table) {p : Nat} (hp : p ∈ ports) (hs : short p = true)
    {pfx : List UInt8} {L S : List (BitVec 64)} {V : List (List Nat)} {slot : Nat → Option Nat}
    (hsub : ∀ r ∈ absorb (projections pub) p (firstBlock (frame pfx L V 31)) slot,
      r ∈ ordinary (projections pub))
    (hl : V.length = L.length) (hS : S.length = L.length)
    (hslot : ∀ j s, slot j = some s → ∀ i, i < 64 → (projections pub s ^^^ projLit s).getLsbD i =
      (decide (8 * pfx.length ≤ 64 * j + i) && wordsBit S (64 * j + i - 8 * pfx.length)))
    (hnone : ∀ j, slot j = none → ∀ i, i < 64 →
      (decide (8 * pfx.length ≤ 64 * j + i) && wordsBit S (64 * j + i - 8 * pfx.length)) = false)
    (hcap : ∀ j, 17 ≤ j → slot j = none) (hM : pfx.length + 8 * L.length < 136) :
    (List.range 4).map (fun i => table (lane p 12 i)) =
      PanZk.Pool.PoolSpend.hash32Lo pfx (zx (zx L (V.map (xorAll table))) S) := by
  obtain ⟨hin, hc⟩ := Sat.first h hsub hl hS hslot hnone hcap
  have hlen : (zx (zx L (V.map (xorAll table))) S).length = L.length := by simp [hl, hS]
  have h135 : k256Last (pfx.length + 8 * L.length) = 135 := by unfold k256Last; omega
  have ho := Sat.turboOut h hp hs (M := pfx ++ (zx (zx L (V.map (xorAll table))) S).flatMap le8)
    (by rw [List.length_append, flatMap_le8_length, hlen]; exact hM)
    (fun j hj => by rw [hin j hj, h135]; rfl) hc
  show [table (lane p 12 0), table (lane p 12 1), table (lane p 12 2), table (lane p 12 3)] = _
  rw [ho 0 (by decide), ho 1 (by decide), ho 2 (by decide), ho 3 (by decide)]
  rfl

/-- A two-block note absorbed by ports `p` and `q`. -/
theorem Sat.noteDigest (h : Sat pub table) {p q : Nat} (hp : p ∈ ports) (hq : q ∈ ports)
    (hs : short p = false) (hs' : short q = false) {L S : List (BitVec 64)} {V : List (List Nat)}
    {slot : Nat → Option Nat}
    (hsub : ∀ r ∈ absorb (projections pub) p (firstBlock (frame drgpn5kTag L V 1)) slot,
      r ∈ ordinary (projections pub))
    (hsub' : ∀ r ∈ absorb (projections pub) q (secondBlock p (frame drgpn5kTag L V 1)) (fun _ => none),
      r ∈ ordinary (projections pub))
    (hL : L.length = 17) (hl : V.length = L.length) (hS : S.length = L.length)
    (hslot : ∀ j s, slot j = some s → ∀ i, i < 64 → (projections pub s ^^^ projLit s).getLsbD i =
      (decide (8 * 7 ≤ 64 * j + i) && wordsBit S (64 * j + i - 8 * 7)))
    (hnone : ∀ j, (slot j = none ∨ 17 ≤ j) → ∀ i, i < 64 →
      (decide (8 * 7 ≤ 64 * j + i) && wordsBit S (64 * j + i - 8 * 7)) = false)
    (hcap : ∀ j, 17 ≤ j → slot j = none) :
    (List.range 4).map (fun i => table (lane q 24 i)) =
      keccak256Words (drgpn5kTag ++ (zx (zx L (V.map (xorAll table))) S).flatMap le8) := by
  obtain ⟨hin, hc⟩ := Sat.first h hsub hl hS hslot (fun j e => hnone j (Or.inl e)) hcap
  obtain ⟨hin', hc'⟩ := Sat.second h hsub' hl hS (fun j hj => hnone j (Or.inr hj))
  have hlen : (zx (zx L (V.map (xorAll table))) S).length = 17 := by simp [hl, hS, hL]
  have hM : (drgpn5kTag ++ (zx (zx L (V.map (xorAll table))) S).flatMap le8).length = 143 := by
    rw [List.length_append, flatMap_le8_length, hlen]; rfl
  have hpad : k256Pad (drgpn5kTag ++ (zx (zx L (V.map (xorAll table))) S).flatMap le8) =
      padAt (drgpn5kTag ++ (zx (zx L (V.map (xorAll table))) S).flatMap le8) 1
        (k256Last (drgpn5kTag.length + 8 * L.length)) := by
    unfold k256Pad; rw [hM, hL]; rfl
  exact Sat.keccakTwo h hp hq hs hs' (by rw [hM]; decide) (by rw [hM]; decide)
    (fun j hj => by rw [hpad, hin j hj]) hc (fun j hj => by rw [hpad, hin' j hj]) hc'

/-! ## The statement rows -/

theorem outRows_eq (k : Nat → BitVec 64) : outRows k =
    (List.range 4).map (fun i => eqRow (lane 15 24 i) (SlabLin.const (k (8 + i)))) ++
    ((List.range 4).map (fun i => eqRow (lane 20 12 i) (SlabLin.const (k (12 + i)))) ++
    (List.range 4).map (fun i => eqRow (lane 21 12 i) (SlabLin.const (k (16 + i))))) := by
  simp [outRows, List.zipIdx, roundsOf, short]

theorem Sat.outs (h : Sat pub table) (i : Nat) (hi : i < 4) :
    table (lane 15 24 i) = projections pub (8 + i) ∧ table (lane 20 12 i) = projections pub (12 + i) ∧
      table (lane 21 12 i) = projections pub (16 + i) := by
  have m := fun r hr => Sat.out h (r := r) (by rw [outRows_eq]; exact hr)
  refine ⟨?_, ?_, ?_⟩
  · have := (eqRow_sat_iff _ _ _).1 (m _ (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))
    rwa [eval_const] at this
  · have := (eqRow_sat_iff _ _ _).1 (m _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))))
    rwa [eval_const] at this
  · have := (eqRow_sat_iff _ _ _).1 (m _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))))
    rwa [eval_const] at this

/-! ## Where the statement enters the blocks -/

theorem scope_slot {amt scope rest : List (BitVec 64)} (ha : amt.length = 2) (hs : scope.length = 4)
    {pub : List (BitVec 64)} (hp : projBytes pub = projCanon amt scope rest) :
    ∀ j s, scopeSlot j = some s → ∀ i, i < 64 → (projections pub s ^^^ projLit s).getLsbD i =
      (decide (8 * nf5Tag.length ≤ 64 * j + i) &&
        wordsBit (List.replicate 9 0#64 ++ scope) (64 * j + i - 8 * nf5Tag.length)) := by
  intro j s e i hi
  unfold scopeSlot at e
  split at e
  · rename_i hj
    cases e
    rw [projections_lit_bit amt scope rest ha hs hp _ i hi, wordsBit_append, wordsBit_zeros,
      wordsBit_ge amt _ (by rw [ha]; omega), show nf5Tag.length = 7 from rfl, List.length_replicate,
      decide_eq_false (show ¬ 512 ≤ 64 * (j - 6) + i by omega),
      decide_eq_true (show 8 * 7 ≤ 64 * j + i by omega),
      show 64 * j + i - 8 * 7 - 64 * 9 = 64 * (j - 6) + i - 248 by omega]
    by_cases h248 : 248 ≤ 64 * (j - 6) + i
    · rw [decide_eq_true h248, decide_eq_true (show 64 * 9 ≤ 64 * j + i - 8 * 7 by omega)]
      simp
    · rw [decide_eq_false h248, decide_eq_false (show ¬ 64 * 9 ≤ 64 * j + i - 8 * 7 by omega)]
      simp
  · cases e

theorem scope_none (scope : List (BitVec 64)) (hs : scope.length = 4) :
    ∀ j, scopeSlot j = none → ∀ i, i < 64 →
      (decide (8 * nf5Tag.length ≤ 64 * j + i) &&
        wordsBit (List.replicate 9 0#64 ++ scope) (64 * j + i - 8 * nf5Tag.length)) = false := by
  intro j e i hi
  unfold scopeSlot at e
  split at e
  · cases e
  · rename_i hj
    rw [wordsBit_append, wordsBit_zeros, List.length_replicate, show nf5Tag.length = 7 from rfl]
    by_cases h1 : 9 ≤ j
    · rw [wordsBit_ge scope _ (by rw [hs]; omega)]
      simp
    · rw [decide_eq_false (show ¬ 64 * 9 ≤ 64 * j + i - 8 * 7 by omega)]
      simp

theorem note_slot {amt scope rest : List (BitVec 64)} (ha : amt.length = 2) (hs : scope.length = 4)
    {pub : List (BitVec 64)} (hp : projBytes pub = projCanon amt scope rest) :
    ∀ j s, noteSlot j = some s → ∀ i, i < 64 → (projections pub s ^^^ projLit s).getLsbD i =
      (decide (8 * 7 ≤ 64 * j + i) &&
        wordsBit (List.replicate 4 0#64 ++ amt ++ List.replicate 11 0#64) (64 * j + i - 8 * 7)) := by
  intro j s e i hi
  unfold noteSlot at e
  split at e
  · rename_i hj
    cases e
    rw [projections_lit_bit amt scope rest ha hs hp _ i hi, wordsBit_append, wordsBit_append,
      wordsBit_zeros, wordsBit_zeros, List.length_append, List.length_replicate, ha,
      decide_eq_false (show ¬ 512 ≤ 64 * (j - 4) + i by omega),
      decide_eq_false (show ¬ 248 ≤ 64 * (j - 4) + i by omega),
      decide_eq_true (show 8 * 7 ≤ 64 * j + i by omega),
      show 64 * j + i - 8 * 7 - 64 * 4 = 64 * (j - 4) + i - 56 by omega]
    by_cases h56 : 56 ≤ 64 * (j - 4) + i
    · rw [decide_eq_true h56, decide_eq_true (show 64 * 4 ≤ 64 * j + i - 8 * 7 by omega)]
      simp
    · rw [decide_eq_false h56, decide_eq_false (show ¬ 64 * 4 ≤ 64 * j + i - 8 * 7 by omega)]
      simp
  · cases e

theorem note_none (amt : List (BitVec 64)) (ha : amt.length = 2) :
    ∀ j, (noteSlot j = none ∨ 17 ≤ j) → ∀ i, i < 64 →
      (decide (8 * 7 ≤ 64 * j + i) &&
        wordsBit (List.replicate 4 0#64 ++ amt ++ List.replicate 11 0#64) (64 * j + i - 8 * 7)) = false := by
  intro j e i hi
  have hj : j < 4 ∨ 7 ≤ j := by
    rcases e with e | e
    · unfold noteSlot at e
      split at e
      · cases e
      · omega
    · omega
  rw [wordsBit_append, wordsBit_append, wordsBit_zeros, wordsBit_zeros, List.length_replicate]
  rcases hj with hj | hj
  · rw [decide_eq_false (show ¬ 64 * 4 ≤ 64 * j + i - 8 * 7 by omega)]
    simp
  · rw [wordsBit_ge amt _ (by rw [ha]; omega)]
    simp

theorem zeros_none (n : Nat) (p j i : Nat) :
    (decide (8 * p ≤ 64 * j + i) && wordsBit (List.replicate n 0#64) (64 * j + i - 8 * p)) = false := by
  rw [wordsBit_zeros]; simp

/-! ## The withdrawal -/

/-- The opening words: key, guardian root, note salt, dummy salt. -/
def openWords (w : Nat → BitVec 64) (at' n : Nat) : List (BitVec 64) :=
  (List.range n).map fun i => w (at' + i)

/-- The digest of port `p`. -/
def outWords (w : Nat → BitVec 64) (p : Nat) : List (BitVec 64) :=
  (List.range 4).map fun i => w (lane p (roundsOf p) i)

theorem openWords_length (w : Nat → BitVec 64) (a n : Nat) : (openWords w a n).length = n := by
  simp [openWords]

theorem outWords_length (w : Nat → BitVec 64) (p : Nat) : (outWords w p).length = 4 := by
  simp [outWords]

theorem port_mem {p : Nat} (hp : 16 ≤ p ∧ p < 24) : p ∈ ports := by
  unfold ports
  simp only [List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil]
  omega

section blocks
variable (h : Sat pub table)
include h

theorem Sat.pkBlock : outWords table 18 = pkPrf5 (openWords table keyAt 4) := by
  have d := Sat.turboDigest h (p := 18) (port_mem ⟨by decide, by decide⟩) rfl
    (pfx := pk5Tag) (L := List.replicate 4 0#64) (S := List.replicate 4 0#64) (V := words keyAt 4)
    (slot := fun _ => none)
    (fun r hr => by
      have hr' : r ∈ absorb (projections pub) 18 (firstBlock pkFrame) (fun _ => none) := hr
      unfold ordinary; simp only [List.mem_append, hr', true_or, or_true])
    (by simp [words]) (by simp) (fun _ _ e => by cases e) (fun j _ i _ => zeros_none _ _ _ _)
    (fun _ _ => rfl) (by decide)
  rw [words_xor, zx_zero_left 4 _ (by simp), zx_zero_right 4 _ (by simp)] at d
  exact d

theorem Sat.ownerBlock :
    outWords table 19 = ownerRoot5 (outWords table 18) (openWords table guardAt 4) := by
  have d := Sat.turboDigest h (p := 19) (port_mem ⟨by decide, by decide⟩) rfl
    (pfx := own5Tag) (L := List.replicate 8 0#64) (S := List.replicate 8 0#64)
    (V := digest 18 ++ words guardAt 4) (slot := fun _ => none)
    (fun r hr => by
      have hr' : r ∈ absorb (projections pub) 19 (firstBlock ownerFrame) (fun _ => none) := hr
      unfold ordinary; simp only [List.mem_append, hr', true_or, or_true])
    (by simp [words, digest]) (by simp) (fun _ _ e => by cases e) (fun j _ i _ => zeros_none _ _ _ _)
    (fun _ _ => rfl) (by decide)
  rw [List.map_append, words_xor, digest_xor, zx_zero_left 8 _ (by simp),
    zx_zero_right 8 _ (by simp)] at d
  exact d

end blocks

theorem note_msg (amt ow sa : List (BitVec 64)) (ha : amt.length = 2) (ho : ow.length = 4)
    (hs : sa.length = 3) :
    zx (zx (List.replicate 17 0#64) (List.replicate 6 0#64 ++ ow ++ List.replicate 4 0#64 ++ sa))
      (List.replicate 4 0#64 ++ amt ++ List.replicate 11 0#64) =
      List.replicate 4 0#64 ++ amt ++ ow ++ List.replicate 4 0#64 ++ sa := by
  rw [zx_zero_left 17 _ (by simp [ho, hs])]
  rw [show List.replicate 6 0#64 = List.replicate 4 0#64 ++ List.replicate 2 0#64 from rfl,
    show List.replicate 11 0#64 = List.replicate 4 0#64 ++ (List.replicate 4 0#64 ++ List.replicate 3 0#64)
      from rfl]
  simp only [List.append_assoc]
  rw [zx_append _ _ _ _ (by simp), zx_append _ _ _ _ (by simp [ha]), zx_append _ _ _ _ (by simp [ho]),
    zx_append _ _ _ _ (by simp), zx_zero_left 4 _ (by simp), zx_zero_left 2 _ ha,
    zx_zero_right 4 _ ho, zx_zero_right 3 _ hs]

theorem nf_msg (key cm : List (BitVec 64)) (x : BitVec 64) (scope : List (BitVec 64))
    (hk : key.length = 4) (hc : cm.length = 4) (hs : scope.length = 4) :
    zx (zx (List.replicate 8 0#64 ++ [0#64] ++ List.replicate 4 0#64) (key ++ cm ++ [x] ++ List.replicate 4 0#64))
      (List.replicate 9 0#64 ++ scope) = key ++ cm ++ [x] ++ scope := by
  rw [show List.replicate 8 0#64 ++ [0#64] ++ List.replicate 4 0#64 = List.replicate 13 0#64 from rfl,
    zx_zero_left 13 _ (by simp [hk, hc]),
    zx_append _ _ _ _ (by simp [hk, hc]), zx_zero_right 9 _ (by simp [hk, hc]), zx_zero_left 4 _ hs]

theorem dnf_msg (key cm : List (BitVec 64)) (x : BitVec 64) (scope : List (BitVec 64))
    (hk : key.length = 4) (hc : cm.length = 4) (hs : scope.length = 4) :
    zx (zx (List.replicate 8 0#64 ++ [x] ++ List.replicate 4 0#64) (key ++ cm ++ List.replicate 5 0#64))
      (List.replicate 9 0#64 ++ scope) = key ++ cm ++ [x] ++ scope := by
  rw [show List.replicate 5 0#64 = [0#64] ++ List.replicate 4 0#64 from rfl, ← List.append_assoc,
    zx_append _ _ _ _ (by simp [hk, hc]),
    zx_append (List.replicate 8 0#64) [x] (key ++ cm) [0#64] (by simp [hk, hc]),
    zx_zero_left 8 _ (by simp [hk, hc]),
    show zx [x] [0#64] = [x] from congrArg (· :: []) BitVec.xor_zero,
    zx_zero_left 4 _ (by simp), zx_append _ _ _ _ (by simp [hk, hc]),
    zx_zero_right 9 _ (by simp [hk, hc]), zx_zero_left 4 _ hs]

section blocks2
variable (h : Sat pub table) {amt scope rest : List (BitVec 64)} (ha : amt.length = 2)
  (hs : scope.length = 4) (hp : projBytes pub = projCanon amt scope rest)
include h ha hs hp

theorem Sat.realNoteDigest : outWords table 17 = keccak256Words (drgpn5kTag ++
    (List.replicate 4 0#64 ++ amt ++ outWords table 19 ++ List.replicate 4 0#64 ++
      openWords table saltAt 3).flatMap le8) := by
  have d := Sat.noteDigest h (p := 16) (q := 17) (port_mem ⟨by decide, by decide⟩)
    (port_mem ⟨by decide, by decide⟩) rfl rfl
    (L := List.replicate 17 0#64) (S := List.replicate 4 0#64 ++ amt ++ List.replicate 11 0#64)
    (V := List.replicate 6 [] ++ digest 19 ++ List.replicate 4 [] ++ words saltAt 3) (slot := noteSlot)
    (fun r hr => by
      have hr' : r ∈ absorb (projections pub) 16 (firstBlock realNote) noteSlot := hr
      unfold ordinary; simp only [List.mem_append, hr', true_or, or_true])
    (fun r hr => by
      have hr' : r ∈ absorb (projections pub) 17 (secondBlock 16 realNote) (fun _ => none) := hr
      unfold ordinary; simp only [List.mem_append, hr', true_or, or_true])
    rfl (by simp [digest, words]) (by simp [ha]) (note_slot ha hs hp) (note_none amt ha)
    (fun j hj => by unfold noteSlot; rw [ite_eq_right (by omega)])
  rw [List.map_append, List.map_append, List.map_append, empty_xor, empty_xor, digest_xor, words_xor,
    note_msg amt _ _ ha (by simp) (by simp)] at d
  exact d

theorem Sat.realNf : outWords table 20 =
    note5Nullifier (openWords table keyAt 4) (outWords table 17) (leafIndex table) scope := by
  have d := Sat.turboDigest h (p := 20) (port_mem ⟨by decide, by decide⟩) rfl
    (pfx := nf5Tag) (L := nullifierLits 0#64) (S := List.replicate 9 0#64 ++ scope)
    (V := words keyAt 4 ++ digest 17 ++ [indexWord] ++ List.replicate 4 []) (slot := scopeSlot)
    (fun r hr => by
      have hr' : r ∈ absorb (projections pub) 20 (firstBlock realNullifier) scopeSlot := hr
      unfold ordinary; simp only [List.mem_append, hr', true_or, or_true])
    (by simp [words, digest, nullifierLits]) (by simp [hs, nullifierLits])
    (scope_slot ha hs hp) (scope_none scope hs)
    (fun j hj => by unfold scopeSlot; rw [ite_eq_right (by omega)]) (by decide)
  rw [List.map_append, List.map_append, List.map_append, words_xor, digest_xor, empty_xor,
    show [indexWord].map (xorAll table) = [leafIndex table] from rfl] at d
  unfold nullifierLits at d
  rw [nf_msg _ _ _ _ (by simp) (by simp) hs] at d
  exact d

theorem Sat.dummyNf : outWords table 21 =
    note5Nullifier (openWords table keyAt 4) (outWords table 23) dummyIndex scope := by
  have d := Sat.turboDigest h (p := 21) (port_mem ⟨by decide, by decide⟩) rfl
    (pfx := nf5Tag) (L := nullifierLits dummyIndex) (S := List.replicate 9 0#64 ++ scope)
    (V := words keyAt 4 ++ digest 23 ++ List.replicate 5 []) (slot := scopeSlot)
    (fun r hr => by
      have hr' : r ∈ absorb (projections pub) 21 (firstBlock dummyNullifier) scopeSlot := hr
      unfold ordinary; simp only [List.mem_append, hr', true_or, or_true])
    (by simp [words, digest, nullifierLits]) (by simp [hs, nullifierLits])
    (scope_slot ha hs hp) (scope_none scope hs)
    (fun j hj => by unfold scopeSlot; rw [ite_eq_right (by omega)]) (by decide)
  rw [List.map_append, List.map_append, words_xor, digest_xor, empty_xor] at d
  unfold nullifierLits at d
  rw [dnf_msg _ _ _ _ (by simp) (by simp) hs] at d
  exact d

end blocks2

theorem Sat.dummyNoteDigest (h : Sat pub table) : outWords table 23 = keccak256Words (drgpn5kTag ++
    (List.replicate 4 0#64 ++ List.replicate 2 0#64 ++ outWords table 19 ++ List.replicate 4 0#64 ++
      openWords table dummySaltAt 3).flatMap le8) := by
  have d := Sat.noteDigest h (p := 22) (q := 23) (port_mem ⟨by decide, by decide⟩)
    (port_mem ⟨by decide, by decide⟩) rfl rfl
    (L := List.replicate 17 0#64)
    (S := List.replicate 4 0#64 ++ List.replicate 2 0#64 ++ List.replicate 11 0#64)
    (V := List.replicate 6 [] ++ digest 19 ++ List.replicate 4 [] ++ words dummySaltAt 3)
    (slot := fun _ => none)
    (fun r hr => by
      have hr' : r ∈ absorb (projections pub) 22 (firstBlock dummyNote) (fun _ => none) := hr
      unfold ordinary; simp only [List.mem_append, hr', true_or, or_true])
    (fun r hr => by
      have hr' : r ∈ absorb (projections pub) 23 (secondBlock 22 dummyNote) (fun _ => none) := hr
      unfold ordinary; simp only [List.mem_append, hr', or_true])
    rfl (by simp [digest, words]) (by simp) (fun _ _ e => by cases e)
    (fun j _ i _ => by
      rw [show List.replicate 4 0#64 ++ List.replicate 2 0#64 ++ List.replicate 11 0#64 =
        List.replicate 17 0#64 from rfl]
      exact zeros_none _ _ _ _)
    (fun _ _ => rfl)
  rw [List.map_append, List.map_append, List.map_append, empty_xor, empty_xor, digest_xor, words_xor,
    note_msg _ _ _ (by simp) (by simp) (by simp)] at d
  exact d

/-! ## Validity -/

theorem seg (A B C : List (BitVec 64)) (hA : A.length = 4) (hB : B.length = 4) (hC : C.length = 4) :
    (List.range 4).map (fun i => (A ++ B ++ C).getD i 0#64) = A ∧
    (List.range 4).map (fun i => (A ++ B ++ C).getD (4 + i) 0#64) = B ∧
    (List.range 4).map (fun i => (A ++ B ++ C).getD (8 + i) 0#64) = C := by
  match A, B, C, hA, hB, hC with
  | [_, _, _, _], [_, _, _, _], [_, _, _, _], _, _, _ => exact ⟨rfl, rfl, rfl⟩

theorem u128_zero : u128BeWords 0 = List.replicate 2 0#64 := by decide

/-- The commitment of the empty note, the one the vault compares unused outputs with. -/
def emptyNote : List (BitVec 64) :=
  evmNoteCommit (List.replicate 4 0#64) 0 (List.replicate 4 0#64) (List.replicate 4 0#64)
    (List.replicate 3 0#64)

/-- **A table that satisfies every ExitP gate for a full withdrawal statement
carries a valid depth-16 vault spend for it**: input 0 is a real note under
`poolRoot` worth the whole public amount `v`, input 1 a zero-value dummy with
index word `2^63` under the same key, and the three outputs are empty. The
key, guardian root, both salts and the leaf index are words of the table.

The statement is the vault's 44 words with `pubOut` the `uint256` of `v`.
Hypotheses and who discharges them: `hv`, `hnf`, `hcm0`-`hcm2` and `hasset` are
the receiver's checks on the request (`p3_private_exit::validate`: high half of
`pubOut` zero, distinct nullifiers, empty outputs, native asset); `recipient`
and `memoHash` are bound by the transcript and read by the vault. -/
theorem valid (scope root nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset recipient memoHash :
      List (BitVec 64)) (v : Nat)
    (h1 : scope.length = 4) (h2 : root.length = 4) (h3 : nf0.length = 4) (h4 : nf1.length = 4)
    (h5 : cmOut0.length = 4) (h6 : cmOut1.length = 4) (h7 : cmOut2.length = 4)
    (h8 : pubAsset.length = 4) (hv : v < 2 ^ 128) (hnf : nf0 ≠ nf1)
    (hcm0 : cmOut0 = emptyNote) (hcm1 : cmOut1 = emptyNote) (hcm2 : cmOut2 = emptyNote)
    (hasset : pubAsset = List.replicate 4 0#64) (table : Nat → BitVec 64)
    (h : Sat (mkEvmJsPubIo scope root nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset (u256OfU128Words v)
      recipient memoHash) table) :
    ∃ V : ValidPool5JoinSplitEvm 16 scope root nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset
      (u256OfU128Words v) recipient memoHash,
      V.inVal0 = v ∧ V.in0.isDummy = false ∧ V.in0.skSpend = openWords table keyAt 4 ∧
      V.in0.guardRoot = openWords table guardAt 4 ∧ V.in0.salt = openWords table saltAt 3 ∧
      V.in0.leafIdx = leafIndex table ∧ V.in1.isDummy = true ∧
      V.in1.salt = openWords table dummySaltAt 3 := by
  have hp := projBytes_stmt scope root nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset recipient memoHash v
    h1 h2 h3 h4 h5 h6 h7 h8
  have ha : (u128BeWords v).length = 2 := rfl
  have pk := Sat.pkBlock h
  have own := Sat.ownerBlock h
  have cm := Sat.realNoteDigest h ha h1 hp
  have nfr := Sat.realNf h ha h1 hp
  have nfd := Sat.dummyNf h ha h1 hp
  have dcm := Sat.dummyNoteDigest h
  obtain ⟨sr, s0, s1⟩ := seg root nf0 nf1 h2 h3 h4
  have out15 : outWords table 15 = root := by
    rw [← sr]
    apply List.map_congr_left
    intro i hi
    show table (lane 15 24 i) = _
    rw [(Sat.outs h i (List.mem_range.1 hi)).1, projections_out _ _ _ ha h1 hp]
  have out20 : outWords table 20 = nf0 := by
    rw [← s0]
    apply List.map_congr_left
    intro i hi
    show table (lane 20 12 i) = _
    rw [(Sat.outs h i (List.mem_range.1 hi)).2.1, show 12 + i = 8 + (4 + i) by omega,
      projections_out _ _ _ ha h1 hp]
  have out21 : outWords table 21 = nf1 := by
    rw [← s1]
    apply List.map_congr_left
    intro i hi
    show table (lane 21 12 i) = _
    rw [(Sat.outs h i (List.mem_range.1 hi)).2.2, show 16 + i = 8 + (8 + i) by omega,
      projections_out _ _ _ ha h1 hp]
  obtain ⟨hlt, -⟩ := Sat.indexBits h
  obtain ⟨ps, hlen, hwf, hroot, hmod⟩ := Sat.path h 16 (Nat.le_refl _)
  have c16 : curL table 16 = outWords table 15 := rfl
  have c0 : curL table 0 = outWords table 17 := rfl
  rw [c16, c0, out15] at hroot
  rw [Nat.mod_eq_of_lt hlt] at hmod
  have cmEq : outWords table 17 = evmNoteCommit (List.replicate 4 0#64) v
      (ownerRoot5 (pkPrf5 (openWords table keyAt 4)) (openWords table guardAt 4))
      (List.replicate 4 0#64) (openWords table saltAt 3) := by
    rw [cm, own, pk]; rfl
  have dcmEq : outWords table 23 = evmNoteCommit (List.replicate 4 0#64) 0
      (ownerRoot5 (pkPrf5 (openWords table keyAt 4)) (openWords table guardAt 4))
      (List.replicate 4 0#64) (openWords table dummySaltAt 3) := by
    rw [dcm, own, pk]
    unfold evmNoteCommit evmNoteWords
    rw [u128_zero]
  refine ⟨{
    txAsset := List.replicate 4 0#64
    inVal0 := v
    inVal1 := 0
    in0 := {
      isDummy := false
      skSpend := openWords table keyAt 4
      guardRoot := openWords table guardAt 4
      asset := List.replicate 4 0#64
      appTag := List.replicate 4 0#64
      salt := openWords table saltAt 3
      leafIdx := leafIndex table
      hsk := openWords_length _ _ _
      hguard := openWords_length _ _ _
      hasset := List.length_replicate
      happ := List.length_replicate
      hsalt := openWords_length _ _ _
      hinLt := hv
      hleafBnd := fun _ => by rw [show (4 : Nat) ^ 16 = 2 ^ 32 by decide]; exact hlt
      hdummyIdx := fun e => by cases e
      hdummyZero := fun e => by cases e
      hrealAsset := fun _ => rfl
      hrealStandard := fun _ => rfl
      hnf := by rw [← out20, nfr, cmEq]
      hrealMember := fun _ => ⟨ps, hlen, hwf, by rw [← cmEq]; exact hroot.symm, hmod.symm⟩ }
    in1 := {
      isDummy := true
      skSpend := openWords table keyAt 4
      guardRoot := openWords table guardAt 4
      asset := List.replicate 4 0#64
      appTag := List.replicate 4 0#64
      salt := openWords table dummySaltAt 3
      leafIdx := dummyIndex
      hsk := openWords_length _ _ _
      hguard := openWords_length _ _ _
      hasset := List.length_replicate
      happ := List.length_replicate
      hsalt := openWords_length _ _ _
      hinLt := by decide
      hleafBnd := fun e => by cases e
      hdummyIdx := fun _ => by unfold dummyIndex; decide
      hdummyZero := fun _ => rfl
      hrealAsset := fun e => by cases e
      hrealStandard := fun e => by cases e
      hnf := by rw [← out21, nfd, dcmEq]
      hrealMember := fun e => by cases e }
    outVal0 := 0
    outOwner0 := List.replicate 4 0#64
    outAppTag0 := List.replicate 4 0#64
    outSalt0 := List.replicate 3 0#64
    outVal1 := 0
    outOwner1 := List.replicate 4 0#64
    outSalt1 := List.replicate 3 0#64
    outVal2 := 0
    outOwner2 := List.replicate 4 0#64
    outSalt2 := List.replicate 3 0#64
    pubOutVal := v
    htxAsset := List.length_replicate
    houtOwner0 := List.length_replicate
    houtAppTag0 := List.length_replicate
    houtSalt0 := List.length_replicate
    houtOwner1 := List.length_replicate
    houtSalt1 := List.length_replicate
    houtOwner2 := List.length_replicate
    houtSalt2 := List.length_replicate
    houtLt := ⟨by decide, by decide, by decide, hv⟩
    hnfDistinct := hnf
    hconserve := by omega
    hinNoOverflow := by omega
    hcmOut0 := hcm0
    hcmOut1 := hcm1
    hcmOut2 := hcm2
    hpubOut := rfl
    hpubAssetOn := fun _ => hasset
    hpubAssetOff := fun _ => hasset }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

section
open Dsig.Piop Dsig.Piop.Twist CommRingOps
open Dreggference.Evm.NativePaymentSound Dreggference.Evm.P3ExitProgram
variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **Interactive soundness of ExitP for full withdrawals.** Unless the
committed table carries a valid vault spend of the statement (`valid`'s
conclusion), at most `125 |S|^62` of the `|S|^63` challenge tuples pass with an
authenticated opening, plus those where the opening is false. The
hypotheses are those of `P3ExitProgram.sound` and of `valid`. -/
theorem sound_withdrawal (two : ∀ x : R, add x x = zero) {S : List R} (hS : S.Nodup)
    (basis : Nat → R) (lay : Layout)
    (scope root nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset recipient memoHash : List (BitVec 64)) (v : Nat)
    (h1 : scope.length = 4) (h2 : root.length = 4) (h3 : nf0.length = 4) (h4 : nf1.length = 4)
    (h5 : cmOut0.length = 4) (h6 : cmOut1.length = 4) (h7 : cmOut2.length = 4)
    (h8 : pubAsset.length = 4) (h9 : recipient.length = 4) (h10 : memoHash.length = 4)
    (hv : v < 2 ^ 128) (hnf : nf0 ≠ nf1)
    (hcm0 : cmOut0 = emptyNote) (hcm1 : cmOut1 = emptyNote) (hcm2 : cmOut2 = emptyNote)
    (hasset : pubAsset = List.replicate 4 0#64)
    (w : Nat → BitVec 64) (z : Nat → R) (hz : logical z = P3S03Program.bits w) (A : Strategy R)
    (O : Opening R)
    (bad : ¬ ∃ V : ValidPool5JoinSplitEvm 16 scope root nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset
      (u256OfU128Words v) recipient memoHash,
      V.inVal0 = v ∧ V.in0.isDummy = false ∧ V.in0.skSpend = openWords w keyAt 4 ∧
      V.in0.guardRoot = openWords w guardAt 4 ∧ V.in0.salt = openWords w saltAt 3 ∧
      V.in0.leafIdx = leafIndex w ∧ V.in1.isDummy = true ∧ V.in1.salt = openWords w dummySaltAt 3) :
    let pub := mkEvmJsPubIo scope root nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset (u256OfU128Words v)
      recipient memoHash
    ((tuples S 63).filter (authenticated (system basis pub).program A O 20)).length * S.length ≤
      125 * S.length ^ 63 + ((tuples S 63).filter (falseOpening z O 20)).length * S.length :=
  sound two hS basis (by simp [mkEvmJsPubIo, u256OfU128Words, u128BeWords, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, h10]) lay w z hz A O fun sat => bad (valid scope root nf0 nf1 cmOut0 cmOut1 cmOut2
      pubAsset recipient memoHash v h1 h2 h3 h4 h5 h6 h7 h8 hv hnf hcm0 hcm1 hcm2 hasset w sat)

end

end Dreggference.Evm.P3ExitValid

open Dreggference.Evm.P3ExitValid in
#assert_std_axioms valid sound_withdrawal Sat.path Sat.realNf Sat.dummyNf frame_eval
