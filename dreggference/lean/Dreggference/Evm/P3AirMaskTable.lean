-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3AirMaskRun
import Dreggference.Evm.P3ExitRoundsLoop

/-!
# The masks' field table the AIR verifiers build

`P3AirCommon.expandMasks fields` writes, at `aux`, the equality table of the seven field
coordinates of the table point `v` (`v[8:15]`), entries `0 … fields - 1`, one level per
coordinate from the last to the first. Level `i` reads the `1 + ((fields - 1) >>> (i + 1))` entries
the level before left at `aux + 32 t` and, counting `t` down, writes `(1 + x_i) P_t` at
`aux + 64 t` and `x_i P_t` at `aux + 64 t + 32`; counting down keeps every unread parent.

* `pass_spec`, `level_spec`: one pass and one level;
* `expand_spec`: from memory holding the table point, the table entry `f` of the field coordinates
  sits at `aux + 32 f` for every `f < fields`, and nothing from 96 on outside the slots
  `j`, `ptr`, `a`, `b` and the table's `2 ⌈fields / 2⌉` words changes.

Partial correctness: any exceptional halt is allowed.
-/

namespace Dreggference.Evm.P3AirMaskTable
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.P3WideTimes (word word_length)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_lt rep_add)
open Dreggference.Evm.P3OrdinaryNibble (up_apart)
open Dreggference.Evm.P3WideRead (hp hq)
open Dreggference.Evm.P3OrdinaryFront (ap32)
open Dreggference.Evm.P3WideLine (Fx Ln Good Agree ln_spec good_iff assign)
open Dreggference.Evm.P3OrdinaryTape (tab)
open Dsig.Piop CommRingOps LawfulCommRing
set_option autoImplicit false

/-! ## The statements -/

open Dreggference.Evm.P3AirCommon in
/-- One pass of level `i`: split entry `j - 1`. -/
def body (i : Nat) : EvmStmt := EvmDsl.seqList [
  dec j 1, put a (entry aux (g j)),
  put b (times (g (v + 32*(i+8))) (g a)),
  put ptr (EvmDsl.eAdd (c aux) (EvmDsl.eShl (g j) (c 6))),
  EvmDsl.mstore (g ptr) (EvmDsl.eXor (g a) (g b)), EvmDsl.mstore (EvmDsl.eAdd (g ptr) (c 32)) (g b)]

open Dreggference.Evm.P3AirCommon in
/-- Level `i`. -/
def level (fields i : Nat) : EvmStmt := EvmDsl.seqList [
  put j (c (1 + ((fields - 1) >>> (i+1)))), EvmDsl.whileDo (g j) (body i)]

theorem expand_eq (fields : Nat) : P3AirCommon.expandMasks fields = EvmDsl.seqList [
    P3AirCommon.put P3AirCommon.aux (P3AirCommon.c 1),
    EvmDsl.seqList [level fields 6, level fields 5, level fields 4, level fields 3, level fields 2,
      level fields 1, level fields 0]] := rfl

/-! ## Straight-line steps -/

theorem pstep_sub (cd : Bytes) (G : Nat → UInt8) (a b : Nat) (st : List Nat) :
    pstep cd (.coreOp 0x03) (G, a :: b :: st) = some (G, (2 ^ 256 + a - b) % 2 ^ 256 :: st) := rfl

theorem pstep_shl (cd : Bytes) (G : Nat → UInt8) (a b : Nat) (st : List Nat) :
    pstep cd (.coreOp 0x1b) (G, a :: b :: st) = some (G, (b <<< a) % 2 ^ 256 :: st) := rfl

theorem pstep_xor (cd : Bytes) (G : Nat → UInt8) (a b : Nat) (st : List Nat) :
    pstep cd (.coreOp 0x18) (G, a :: b :: st) = some (G, (a ^^^ b) :: st) := rfl

theorem big : 2 ^ 64 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)

theorem small_mod {x : Nat} (h : x < 2 ^ 64) : x % 2 ^ 256 = x := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h big)

theorem sub_one_mod (n : Nat) (h : n < 2 ^ 64) : (2 ^ 256 + (n + 1) - 1) % 2 ^ 256 = n := by
  rw [show 2 ^ 256 + (n + 1) - 1 = n + 2 ^ 256 by omega, Nat.add_mod_right, small_mod h]

theorem shl_mod (n k : Nat) (h : n * 2 ^ k < 2 ^ 64) : (n <<< k) % 2 ^ 256 = n * 2 ^ k := by
  rw [Nat.shiftLeft_eq, small_mod h]

section Steps
open Dreggference.Evm.P3AirCommon
variable (cd : Bytes) (G : Nat → UInt8)

theorem sub_run {p k : Nat} (hp : p < 2 ^ 256) (hk : k < 2 ^ 256) :
    prun cd (dec p k) (G, []) = some (upd G p (word ((2 ^ 256 + val G p - k) % 2 ^ 256)), []) := by
  simp only [P3AirCommon.dec, put, g, c, EvmDsl.mstore, EvmDsl.eSub, EvmDsl.binOp, EvmDsl.eMload,
    EvmDsl.unOp, EvmDsl.seqList, prun, prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload,
    P3OrdinaryProg.pstep_mstore, pstep_sub, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hk]

theorem entry_run {dst base p : Nat} (hd : dst < 2 ^ 256) (hb : base < 2 ^ 256) (hp : p < 2 ^ 256) :
    prun cd (put dst (entry base (g p))) (G, []) =
      some (upd G dst (word (val G ((base + (val G p <<< 5) % 2 ^ 256) % 2 ^ 256))), []) := by
  simp only [put, entry, slot, g, c, EvmDsl.mstore, EvmDsl.eAdd, EvmDsl.eShl, EvmDsl.binOp, EvmDsl.eMload,
    EvmDsl.unOp, EvmDsl.seqList, prun, prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload,
    P3OrdinaryProg.pstep_mstore, pstep_shl, P3RoundShifts.pstep_add', Nat.mod_eq_of_lt hd,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (show 5 < 2 ^ 256 by decide)]

theorem ptr_run {dst base p : Nat} (hd : dst < 2 ^ 256) (hb : base < 2 ^ 256) (hp : p < 2 ^ 256) :
    prun cd (put dst (EvmDsl.eAdd (c base) (EvmDsl.eShl (g p) (c 6)))) (G, []) =
      some (upd G dst (word ((base + (val G p <<< 6) % 2 ^ 256) % 2 ^ 256)), []) := by
  simp only [put, g, c, EvmDsl.mstore, EvmDsl.eAdd, EvmDsl.eShl, EvmDsl.binOp, EvmDsl.eMload,
    EvmDsl.unOp, EvmDsl.seqList, prun, prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload,
    P3OrdinaryProg.pstep_mstore, pstep_shl, P3RoundShifts.pstep_add', Nat.mod_eq_of_lt hd,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (show 6 < 2 ^ 256 by decide)]

theorem xor_at_run {p x y : Nat} (hp : p < 2 ^ 256) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    prun cd (EvmDsl.mstore (g p) (EvmDsl.eXor (g x) (g y))) (G, []) =
      some (upd G (val G p) (word (val G x ^^^ val G y)), []) := by
  simp only [g, c, EvmDsl.mstore, EvmDsl.eXor, EvmDsl.binOp, EvmDsl.eMload,
    EvmDsl.unOp, EvmDsl.seqList, prun, prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload,
    P3OrdinaryProg.pstep_mstore, pstep_xor, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem next_at_run {p y : Nat} (hp : p < 2 ^ 256) (hy : y < 2 ^ 256) :
    prun cd (EvmDsl.mstore (EvmDsl.eAdd (g p) (c 32)) (g y)) (G, []) =
      some (upd G ((val G p + 32) % 2 ^ 256) (word (val G y)), []) := by
  simp only [g, c, EvmDsl.mstore, EvmDsl.eAdd, EvmDsl.binOp, EvmDsl.eMload,
    EvmDsl.unOp, EvmDsl.seqList, prun, prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload,
    P3OrdinaryProg.pstep_mstore, P3RoundShifts.pstep_add', Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hy,
    Nat.mod_eq_of_lt (show 32 < 2 ^ 256 by decide)]

end Steps

/-! ## One pass -/

/-- The words outside the slots `j`, `ptr`, `a`, `b`. -/
def Out (q : Nat) : Prop := (q < 0x400 ∨ 0x420 ≤ q) ∧ (q < 0x500 ∨ 0x520 ≤ q) ∧ (q < 0x580 ∨ 0x5c0 ≤ q)

section Level
variable (X : Nat) (x : F) (P : Nat → F) (J : Nat) (M : Nat → UInt8)

/-- What a level reads from the memory `M` it starts on: the coordinate `x` at `X` and the parent
entries `P t` at `aux + 32 t`. -/
structure Fit : Prop where
  hX : val M X = rep x
  hP : ∀ t, t < J → val M (0x1900 + 32 * t) = rep (P t)
  X1 : 0x5c0 ≤ X
  X2 : X + 32 ≤ 0x1900
  X3 : X % 32 = 0
  J1 : J ≤ 64

/-- After the passes for the entries `n … J - 1`. -/
structure In (G : Nat → UInt8) (n : Nat) : Prop where
  le : n ≤ J
  cj : val G 0x400 = n
  lo : ∀ t, n ≤ t → t < J → val G (0x1900 + 64 * t) = rep (add (P t) (mul x (P t)))
  hi : ∀ t, n ≤ t → t < J → val G (0x1900 + 64 * t + 32) = rep (mul x (P t))
  kept : ∀ q, 96 ≤ q → Out q → (q < 0x1900 + 64 * n ∨ 0x1900 + 64 * J ≤ q) → G q = M q

variable {X x P J M}
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

open Dreggference.Evm.P3AirCommon in
/-- **One pass**: entry `n` of the parent table splits into entries `2n` and `2n + 1`. -/
theorem pass_spec (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    (hf : Fit X x P J M) {G : Nat → UInt8} {n : Nat} (h : In x P J M G (n + 1)) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun s => ∃ G', Line w G' [] s ∧ In x P J M G' n) R
      (EvmDsl.seqList [
        dec j 1, put a (entry aux (g j)),
        put b (times (g X) (g a)),
        put ptr (EvmDsl.eAdd (c aux) (EvmDsl.eShl (g j) (c 6))),
        EvmDsl.mstore (g ptr) (EvmDsl.eXor (g a) (g b)), EvmDsl.mstore (EvmDsl.eAdd (g ptr) (c 32)) (g b)]) := by
  have hJ := hf.J1
  have hle := h.le
  have hX1 := hf.X1
  have hX2 := hf.X2
  have hn : n < 2 ^ 32 := by omega
  have vP : val G (0x1900 + 32 * n) = rep (P n) := by
    rw [val_congr fun q q1 q2 => h.kept q (by omega) (by unfold Out; omega) (by omega)]
    exact hf.hP n (by omega)
  have vX : val G X = rep x := by
    rw [val_congr fun q q1 q2 => h.kept q (by omega) (by unfold Out; omega) (by omega)]
    exact hf.hX
  -- `j ← j - 1`, `a ← table[j]`
  let G1 := upd G 0x400 (word n)
  have e1 : prun ctx.calldata (dec 0x400 1) (G, []) = some (G1, []) := by
    rw [sub_run _ _ (by decide) (by decide), h.cj, sub_one_mod n (by omega)]
  let G2 := upd G1 0x580 (word (rep (P n)))
  have e2 : prun ctx.calldata (put 0x580 (entry 0x1900 (g 0x400))) (G1, []) = some (G2, []) := by
    rw [entry_run _ _ (by decide) (by decide) (by decide), val_word _ _ (Nat.lt_of_lt_of_le (by omega) big),
      shl_mod n 5 (by omega), small_mod (x := 0x1900 + n * 2 ^ 5) (by omega), ap32 _ _ _ _ (by omega),
      show 0x1900 + n * 2 ^ 5 = 0x1900 + 32 * n by omega, vP]
  have k2 : ∀ q, 96 ≤ q → Out q → G2 q = G q := fun q h1 h2 => by
    unfold Out at h2
    show upd (upd G 0x400 (word n)) 0x580 (word (rep (P n))) q = G q
    rw [up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega)]
  refine hp hR e1 (hp hR e2 ?_)
  -- `b ← x · a`
  let ρ : Nat → F := fun q => if q = X then x else P n
  have hXa : X ≠ 0x580 := by omega
  have hS : ∀ q ∈ [X, 0x580], Good q = true := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact good_iff.2 ⟨by omega, hf.X3, by omega⟩
    · rw [List.mem_singleton.1 hq]; decide
  have hok : (Ln.put 0x5a0 (.mul (.ld X) (.ld 0x580))).ok [X, 0x580] = true := by
    simp only [Ln.ok, Fx.reads, Fx.consts, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
      List.contains_cons, List.contains_nil, beq_self_eq_true, Bool.or_false, Bool.and_true, Bool.true_and,
      Bool.or_true, Bool.true_or]
    decide
  have hA : Agree G2 ρ [X, 0x580] := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · show _ = rep (if q = q then x else P n)
      rw [ite_eq_left rfl, val_congr fun r r1 r2 => k2 r (by omega) (by unfold Out; omega), vX]
    · rw [List.mem_singleton.1 hq]
      show _ = rep (if 0x580 = X then x else P n)
      rw [ite_eq_right (Ne.symm hXa), val_word _ _ (rep_lt _)]
  refine hoare_seq (ln_spec hR hfn hrank _ _ hS hok hA) (P3OrdinaryRun.hoare_ex fun G3 => ?_)
  intro s ⟨hs, hA3, hF3⟩
  have v3b : val G3 0x5a0 = rep (mul x (P n)) := by
    have := hA3 0x5a0 List.mem_cons_self
    rw [this]; show rep (if 0x5a0 = 0x5a0 then _ else _) = _
    rw [ite_eq_left rfl]; show rep (mul (if X = X then x else P n) (if 0x580 = X then x else P n)) = _
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hXa)]
  have v3a : val G3 0x580 = rep (P n) := by
    have := hA3 0x580 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [this]; show rep (if 0x580 = 0x5a0 then _ else if 0x580 = X then x else P n) = _
    rw [ite_eq_right (by decide), ite_eq_right (Ne.symm hXa)]
  have k3 : ∀ q, 96 ≤ q → Out q → G3 q = G q := fun q h1 h2 => by
    unfold Out at h2
    rw [hF3 q h1 fun r hr => by rw [List.mem_singleton.1 hr]; omega]
    exact k2 q h1 (by unfold Out; omega)
  have v3j : val G3 0x400 = n := by
    rw [val_congr fun q q1 q2 => hF3 q (by omega) fun r hr => by rw [List.mem_singleton.1 hr]; omega]
    show val (upd (upd G 0x400 (word n)) 0x580 _) 0x400 = n
    rw [ap32 _ _ _ _ (by omega), val_word _ _ (by omega)]
  have eG3 : val G3 0x400 = n := v3j
  -- `ptr ← aux + 64 j` and the two halves
  let G4 := upd G3 0x500 (word (0x1900 + 64 * n))
  have e4 : prun ctx.calldata (put 0x500 (EvmDsl.eAdd (c 0x1900) (EvmDsl.eShl (g 0x400) (c 6)))) (G3, []) =
      some (G4, []) := by
    rw [ptr_run _ _ (by decide) (by decide) (by decide), v3j, shl_mod n 6 (by omega),
      small_mod (x := 0x1900 + n * 2 ^ 6) (by omega), show 0x1900 + n * 2 ^ 6 = 0x1900 + 64 * n by omega]
  let G5 := upd G4 (0x1900 + 64 * n) (word (rep (P n) ^^^ rep (mul x (P n))))
  have e5 : prun ctx.calldata (EvmDsl.mstore (g 0x500) (EvmDsl.eXor (g 0x580) (g 0x5a0))) (G4, []) =
      some (G5, []) := by
    rw [xor_at_run _ _ (by decide) (by decide) (by decide), val_word _ _ (by omega),
      ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega), v3a, v3b]
  let G6 := upd G5 (0x1900 + 64 * n + 32) (word (rep (mul x (P n))))
  have e6 : prun ctx.calldata (EvmDsl.mstore (EvmDsl.eAdd (g 0x500) (c 32)) (g 0x5a0)) (G5, []) =
      some (G6, []) := by
    rw [next_at_run _ _ (by decide) (by decide), ap32 _ _ _ _ (by omega), val_word _ _ (by omega),
      ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega), v3b, small_mod (by omega)]
  refine hp hR e4 (hp hR e5 (hq hR e6 fun t ht => ⟨G6, ht, ?_⟩)) s hs
  have eG6 : G6 = upd (upd (upd G3 0x500 (word (0x1900 + 64 * n))) (0x1900 + 64 * n)
      (word (rep (P n) ^^^ rep (mul x (P n))))) (0x1900 + 64 * n + 32) (word (rep (mul x (P n)))) := rfl
  rw [eG6]
  have k6 : ∀ q, 96 ≤ q → Out q → (q < 0x1900 + 64 * n ∨ 0x1900 + 64 * n + 64 ≤ q) → G6 q = G q :=
    fun q h1 h2 h3 => by
      have h2' := h2; unfold Out at h2'
      rw [eG6, up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega)]
      exact k3 q h1 h2
  refine ⟨by omega, ?_, fun t t1 t2 => ?_, fun t t1 t2 => ?_, fun q h1 h2 h3 => ?_⟩
  · rw [ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega), v3j]
  · by_cases e : t = n
    · subst e
      rw [ap32 _ _ _ _ (by omega), val_word _ _ (by rw [← rep_add]; exact rep_lt _), rep_add]
    · rw [val_congr fun q q1 q2 => k6 q (by omega) (by unfold Out; omega) (by omega)]
      exact h.lo t (by omega) t2
  · by_cases e : t = n
    · subst e
      exact val_word _ _ (rep_lt _)
    · rw [val_congr fun q q1 q2 => k6 q (by omega) (by unfold Out; omega) (by omega)]
      exact h.hi t (by omega) t2
  · rw [← eG6, k6 q h1 h2 (by omega)]
    exact h.kept q h1 h2 (by omega)

open Dreggference.Evm.P3AirCommon in
/-- **The passes of a level**: from `n` entries left to none. -/
theorem loop_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (hf : Fit X x P J M) {G : Nat → UInt8} {n : Nat} (h0 : In x P J M G n) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun s => ∃ G', Line w G' [] s ∧ In x P J M G' 0) R
      (EvmDsl.whileDo (g j) (EvmDsl.seqList [
        dec j 1, put a (entry aux (g j)),
        put b (times (g X) (g a)),
        put ptr (EvmDsl.eAdd (c aux) (EvmDsl.eShl (g j) (c 6))),
        EvmDsl.mstore (g ptr) (EvmDsl.eXor (g a) (g b)), EvmDsl.mstore (EvmDsl.eAdd (g ptr) (c 32)) (g b)])) := by
  refine hoare_weaken (P := fun s => ∃ G n, Line w G [] s ∧ In x P J M G n)
    (fun t ht => ⟨G, n, ht, h0⟩) (fun _ h => h) (fun _ h => h) ?_
  refine hoare_while hR hE (Ib := fun s => ∃ G n, Line w G [] s ∧ In x P J M G (n + 1))
    (fun s t ⟨G, n, hs, ha⟩ k e => ⟨G, n, line_stable w G [] s t hs k e, ha⟩) ?_ ?_
  · refine P3OrdinaryRun.hoare_ex fun G => P3OrdinaryRun.hoare_ex fun n => ?_
    intro s ⟨hs, hd⟩
    refine P3OrdinaryNibble.cond_branch hR (P3ExitRoundsLoop.ld_c ctx.calldata G 0x400 (by decide) [])
      (fun hc t ht => ⟨G, n - 1, ht, ?_⟩) (fun hc t ht => ⟨G, ht, ?_⟩) s hs
    · rw [hd.cj] at hc
      rw [show n - 1 + 1 = n by omega]; exact hd
    · rw [hd.cj] at hc
      subst hc; exact hd
  · refine P3OrdinaryRun.hoare_ex fun G => P3OrdinaryRun.hoare_ex fun n => ?_
    intro s ⟨hs, hd⟩
    exact hoare_weaken (fun _ h => h) (fun t ⟨G', ht, hg⟩ => ⟨G', n, ht, hg⟩) (fun _ h => h)
      (pass_spec hR hfn hrank hf hd) s hs

open Dreggference.Evm.P3AirCommon in
/-- **A level**: `put j J` and its passes leave `(1 + x) P_t` and `x P_t` at `aux + 64 t` and
`aux + 64 t + 32` for every `t < J`. -/
theorem level_run (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (hf : Fit X x P J M) :
    EvmHoare fns ctx rank hidden (Line w M [])
      (fun s => ∃ G', Line w G' [] s ∧ In x P J M G' 0) R
      (EvmDsl.seqList [put j (c J), EvmDsl.whileDo (g j) (EvmDsl.seqList [
        dec j 1, put a (entry aux (g j)),
        put b (times (g X) (g a)),
        put ptr (EvmDsl.eAdd (c aux) (EvmDsl.eShl (g j) (c 6))),
        EvmDsl.mstore (g ptr) (EvmDsl.eXor (g a) (g b)),
        EvmDsl.mstore (EvmDsl.eAdd (g ptr) (c 32)) (g b)])]) := by
  have hJ := hf.J1
  have e : prun ctx.calldata (put j (c J)) (M, []) = some (upd M 0x400 (word J), []) := by
    simp only [put, c, j, EvmDsl.mstore, EvmDsl.seqList, prun, prun_pushNat, Option.bind_some,
      P3OrdinaryProg.pstep_mstore, small_mod (x := J) (by omega), small_mod (x := 0x400) (by decide)]
  refine hp hR e (loop_spec hR hE hfn hrank hf ⟨Nat.le_refl _, val_word _ _ (by omega),
    fun t t1 t2 => absurd t2 (by omega), fun t t1 t2 => absurd t2 (by omega), fun q h1 h2 h3 => ?_⟩)
  unfold Out at h2
  exact up_apart _ _ _ _ (by omega)

end Level


/-! ## The seven levels -/

/-- The entries level `i` splits. -/
def cnt (fields i : Nat) : Nat := 1 + ((fields - 1) >>> (i + 1))

/-- The field coordinates `k … 6` of a table point (coordinates `8 + k … 14`). -/
def cs (pt : List F) (k : Nat) : List F := ((pt.drop 8).take 7).drop k

theorem cs_cons (pt : List F) (hpt : 15 ≤ pt.length) (k : Nat) (hk : k < 7) :
    cs pt k = pt.getD (8 + k) zero :: cs pt (k + 1) := by
  unfold cs
  have hl : k < ((pt.drop 8).take 7).length := by simp; omega
  rw [List.drop_eq_getElem_cons hl]
  simp [List.getD_eq_getElem?_getD, Nat.add_comm 8 k]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

theorem cs_seven (pt : List F) : cs pt 7 = [] := by
  unfold cs; simp

theorem split_lo (p x : F) : add p (mul x p) = mul (add one x) p := by
  rw [right_distrib, LawfulCommRing.one_mul]

section Expand
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

/-- After the levels from 6 down to `k`: the first `N` entries of the table of the coordinates
`k … 6`, and every word from 96 on outside the slots and `[aux, B)` as in `M0`. -/
structure St (pt : List F) (M0 : Nat → UInt8) (B N k : Nat) (G : Nat → UInt8) : Prop where
  tabs : ∀ s, s < N → val G (0x1900 + 32 * s) = rep (tab (cs pt k) s)
  kept : ∀ q, 96 ≤ q → Out q → (q < 0x1900 ∨ B ≤ q) → G q = M0 q

/-- **One level** takes the table of the coordinates `k + 1 … 6` to that of `k … 6`. -/
theorem step_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (pt : List F) (hpt : 15 ≤ pt.length) {M0 : Nat → UInt8} {B N k fields : Nat}
    (hk : k < 7) (hJN : cnt fields k ≤ N) (hJ : cnt fields k ≤ 64) (hB : 0x1900 + 64 * cnt fields k ≤ B)
    (hX : val M0 (0x1000 + 32 * (k + 8)) = rep (pt.getD (8 + k) zero)) {G : Nat → UInt8}
    (h : St pt M0 B N (k + 1) G) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun s => ∃ G', Line w G' [] s ∧ St pt M0 B (2 * cnt fields k) k G') R (level fields k) := by
  have hf : Fit (0x1000 + 32 * (k + 8)) (pt.getD (8 + k) zero) (tab (cs pt (k + 1))) (cnt fields k) G := by
    have x1 : 0x5c0 ≤ 0x1000 + 32 * (k + 8) := by omega
    have x2 : 0x1000 + 32 * (k + 8) + 32 ≤ 0x1900 :=
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 32
        (show k + 8 ≤ 14 by omega)) _) _) (by decide)
    have x3 : (0x1000 + 32 * (k + 8)) % 32 = 0 := by
      rw [show 0x1000 + 32 * (k + 8) = 32 * (k + 136) by omega]; exact Nat.mul_mod_right 32 _
    refine ⟨?_, fun t ht => h.tabs t (Nat.lt_of_lt_of_le ht hJN), x1, x2, x3, hJ⟩
    rw [val_congr fun q q1 q2 => h.kept q (by omega) (by unfold Out; omega) (by omega)]
    exact hX
  refine hoare_weaken (fun _ h => h) (fun t ⟨G', ht, hi⟩ => ⟨G', ht, ?_, ?_⟩) (fun _ h => h)
    (level_run hR hE hfn hrank hf)
  · intro s hs
    rw [cs_cons pt hpt k hk, P3OrdinaryTape.tab_cons]
    rcases Nat.mod_two_eq_zero_or_one s with e | e
    · have := hi.lo (s / 2) (Nat.zero_le _) (by simp only [cnt] at hs ⊢; omega)
      rw [show 0x1900 + 64 * (s / 2) = 0x1900 + 32 * s by omega, split_lo] at this
      rw [this, ite_eq_right (by omega), LawfulCommRing.mul_comm]
    · have := hi.hi (s / 2) (Nat.zero_le _) (by simp only [cnt] at hs ⊢; omega)
      rw [show 0x1900 + 64 * (s / 2) + 32 = 0x1900 + 32 * s by omega] at this
      rw [this, ite_eq_left e]
  · intro q h1 h2 h3
    rw [hi.kept q h1 h2 (by simp only [cnt] at hB ⊢; omega)]
    exact h.kept q h1 h2 h3

/-- **The field table**: from memory holding the table point `pt` at `v + 32 i`, `expandMasks`
leaves entry `f` of the equality table of the field coordinates `pt[8:15]` at `aux + 32 f` for
every `f < fields`, and changes no word from 96 on outside the slots `j`, `ptr`, `a`, `b` and the
table's first `2 (1 + (fields - 1) / 2)` words. -/
theorem expand_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (fields : Nat) (h1 : 1 ≤ fields) (h2 : fields ≤ 128) (pt : List F)
    (hpt : 15 ≤ pt.length) {M0 : Nat → UInt8}
    (hX : ∀ i, i < 7 → val M0 (0x1000 + 32 * (i + 8)) = rep (pt.getD (8 + i) zero)) :
    EvmHoare fns ctx rank hidden (Line w M0 [])
      (fun s => ∃ G, Line w G [] s ∧
        (∀ f, f < fields → val G (0x1900 + 32 * f) = rep (tab ((pt.drop 8).take 7) f)) ∧
        ∀ q, 96 ≤ q → Out q → (q < 0x1900 ∨ 0x1900 + 64 * cnt fields 0 ≤ q) → G q = M0 q) R
      (P3AirCommon.expandMasks fields) := by
  have c : ∀ k, k < 7 → cnt fields k ≤ cnt fields 0 ∧ cnt fields k ≤ 64 := by
    intro k hk
    simp only [cnt, Nat.shiftRight_eq_div_pow]
    have : (fields - 1) / 2 ^ (k + 1) ≤ (fields - 1) / 2 ^ (0 + 1) :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by decide)
    omega
  have par : ∀ k, k < 6 → cnt fields k ≤ 2 * cnt fields (k + 1) := by
    intro k hk
    simp only [cnt, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 by rw [Nat.pow_succ], ← Nat.div_div_eq_div_mul]
    omega
  have c6 : cnt fields 6 ≤ 1 := by simp only [cnt, Nat.shiftRight_eq_div_pow]; omega
  have cf : fields ≤ 2 * cnt fields 0 := by simp only [cnt, Nat.shiftRight_eq_div_pow]; omega
  let B := 0x1900 + 64 * cnt fields 0
  have st : ∀ k, k < 7 → ∀ N, cnt fields k ≤ N → ∀ G, St pt M0 B N (k + 1) G →
      EvmHoare fns ctx rank hidden (Line w G [])
        (fun s => ∃ G', Line w G' [] s ∧ St pt M0 B (2 * cnt fields k) k G') R (level fields k) :=
    fun k hk N hN G h => step_spec hR hE hfn hrank pt hpt hk hN (c k hk).2
      (by have := (c k hk).1; omega) (hX k hk) h
  let G0 := upd M0 0x1900 (word 1)
  have e : prun ctx.calldata (P3AirCommon.put P3AirCommon.aux (P3AirCommon.c 1)) (M0, []) =
      some (G0, []) := by
    simp only [P3AirCommon.put, P3AirCommon.c, P3AirCommon.aux, EvmDsl.mstore, EvmDsl.seqList, prun,
      prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mstore, small_mod (x := 1) (by decide),
      small_mod (x := 0x1900) (by decide)]
    rfl
  have s7 : St pt M0 B 1 7 G0 := by
    refine ⟨fun s hs => ?_, fun q q1 q2 q3 => ?_⟩
    · rw [show s = 0 by omega, cs_seven, show 0x1900 + 32 * 0 = 0x1900 from rfl,
        val_word _ _ (by decide)]
      exact (P3OrdinaryFront.rep_one).symm
    · exact up_apart _ _ _ _ (by have := (c 0 (by decide)).1; omega)
  rw [expand_eq]
  refine hp hR e ?_
  show EvmHoare _ _ _ _ _ _ _ (.seq (level fields 6) (.seq (level fields 5) (.seq (level fields 4)
    (.seq (level fields 3) (.seq (level fields 2) (.seq (level fields 1) (level fields 0)))))))
  refine hoare_seq (st 6 (by decide) 1 c6 G0 s7) (P3OrdinaryRun.hoare_ex fun G6 => ?_)
  refine P3WideLine.hoare_and' fun h6 => ?_
  refine hoare_seq (st 5 (by decide) _ (par 5 (by decide)) G6 h6) (P3OrdinaryRun.hoare_ex fun G5 => ?_)
  refine P3WideLine.hoare_and' fun h5 => ?_
  refine hoare_seq (st 4 (by decide) _ (par 4 (by decide)) G5 h5) (P3OrdinaryRun.hoare_ex fun G4 => ?_)
  refine P3WideLine.hoare_and' fun h4 => ?_
  refine hoare_seq (st 3 (by decide) _ (par 3 (by decide)) G4 h4) (P3OrdinaryRun.hoare_ex fun G3 => ?_)
  refine P3WideLine.hoare_and' fun h3 => ?_
  refine hoare_seq (st 2 (by decide) _ (par 2 (by decide)) G3 h3) (P3OrdinaryRun.hoare_ex fun G2 => ?_)
  refine P3WideLine.hoare_and' fun h2 => ?_
  refine hoare_seq (st 1 (by decide) _ (par 1 (by decide)) G2 h2) (P3OrdinaryRun.hoare_ex fun G1 => ?_)
  refine P3WideLine.hoare_and' fun h1 => ?_
  refine hoare_weaken (fun _ h => h) (fun t ⟨G', ht, hs⟩ => ⟨G', ht, fun f hf => ?_, hs.kept⟩) (fun _ h => h)
    (st 0 (by decide) _ (par 0 (by decide)) G1 h1)
  have := hs.tabs f (by omega)
  rwa [show cs pt 0 = (pt.drop 8).take 7 from List.drop_zero] at this

end Expand

#assert_std_axioms pass_spec loop_spec level_run step_spec expand_spec

end Dreggference.Evm.P3AirMaskTable
