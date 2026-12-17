-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3OrdinaryNibble

/-!
# The statement projection

`P3NativeOrdinary.publicWords sb fb` reads the statement words of the call data from byte `sb`
on, eight bytes each, and writes into register `2 + sb / 24 + i` the XOR over the sixteen
nibbles `j` of word `i` of entry `nibble j` of nibble table `j` (`projV`). `public_loop` proves
it, with every byte from `0x4e0` on other than those registers unchanged.

`projV_sel` gives the value: when the sixteen tables hold the XORs `sel` of the 64 bit weights
(`Tables`, what `buildPart_spec` leaves for both halves) and the first eight call-data bytes of
the word hold `x` little-endian (`Le8`), `projV` is the XOR of the weights of the bits set in
`x`.
-/

namespace Dreggference.Evm.P3OrdinaryPublic
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.P3OrdinaryProg (put_run pstep_mload pstep_mstore)
open Dreggference.Evm.P3OrdinaryNibble
open Dreggference.Evm.P3OrdinaryTape (regBase)
open Dreggference.Evm.P3WideTimes (word word_length)
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq)
set_option autoImplicit false

/-- The bit position of nibble `j` in the word `CALLDATALOAD` reads. -/
def shiftOf (j : Nat) : Nat := 248 - 8 * (j / 2) + 4 * (j % 2)

def nibS (j : Nat) : EvmStmt :=
  EvmDsl.eMload (EvmDsl.eAdd (EvmDsl.pushNat (0x5000 + 512 * j))
    (EvmDsl.eAnd (EvmDsl.eShr (ldS 0x4a0) (EvmDsl.pushNat (shiftOf j - 5))) (EvmDsl.pushNat 480)))

def bindS : EvmStmt := (List.range 15).foldl (fun acc i => EvmDsl.eXor acc (nibS (i + 1))) (nibS 0)

def pubBody : EvmStmt :=
  .seq (putS 0x4a0 (EvmDsl.eCalldataLoad (ldS 0x400)))
    (.seq (EvmDsl.mstore (ldS 0x420) bindS) (.seq (incS 0x400 8) (incS 0x420 32)))

theorem publicWords_eq (sb fb : Nat) : P3NativeOrdinary.publicWords sb fb =
    .seq (putS 0x400 (EvmDsl.pushNat sb))
      (.seq (putS 0x420 (EvmDsl.pushNat (P3NativeOrdinary.reg (2 + sb / 24))))
        (.whileNz (EvmDsl.eLt (ldS 0x400) (EvmDsl.pushNat fb)) pubBody)) := rfl

/-- The table word nibble `j` of `W` selects. -/
def nib (G : Nat → UInt8) (W j : Nat) : Nat :=
  val G ((0x5000 + 512 * j + ((W >>> (shiftOf j - 5)) &&& 480)) % 2 ^ 256)

def projV (G : Nat → UInt8) (W : Nat) : Nat :=
  (List.range 15).foldl (fun acc i => acc ^^^ nib G W (i + 1)) (nib G W 0)

theorem ldS_run' (cd : Bytes) (G : Nat → UInt8) (a : Nat) {st : List Nat} (ha : a < 2 ^ 256 := by decide) :
    prun cd (ldS a) (G, st) = some (G, val G a :: st) := by
  simp only [ldS, EvmDsl.eMload, EvmDsl.unOp, prun, prun_pushNat, Option.bind_some, pstep_mload,
    Nat.mod_eq_of_lt ha]

theorem pstep_and (cd : Bytes) (F : Nat → UInt8) (a b : Nat) (st : List Nat) :
    pstep cd (.coreOp 0x16) (F, a :: b :: st) = some (F, (a &&& b) :: st) := rfl
theorem pstep_shr (cd : Bytes) (F : Nat → UInt8) (a b : Nat) (st : List Nat) :
    pstep cd (.coreOp 0x1c) (F, a :: b :: st) = some (F, (b >>> a) :: st) := rfl

theorem nibS_run (cd : Bytes) (G : Nat → UInt8) (st : List Nat) (j : Nat) (hj : j < 16) :
    prun cd (nibS j) (G, st) = some (G, nib G (val G 0x4a0) j :: st) := by
  have h1 : shiftOf j - 5 < 2 ^ 256 := by unfold shiftOf; omega
  have h2 : 0x5000 + 512 * j < 2 ^ 256 := by omega
  simp only [nibS, ldS, EvmDsl.eMload, EvmDsl.eAdd, EvmDsl.eAnd, EvmDsl.eShr, EvmDsl.binOp, EvmDsl.unOp,
    EvmDsl.seqList, prun, prun_pushNat, Option.bind_some, pstep_mload, pstep_and, pstep_shr, pstep_add,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, nib]

theorem fold_run (cd : Bytes) (G : Nat → UInt8) : ∀ (xs : List Nat) (a : EvmStmt) (v : Nat),
    (∀ x ∈ xs, x + 1 < 16) → (∀ st, prun cd a (G, st) = some (G, v :: st)) → ∀ st,
    prun cd (xs.foldl (fun acc i => EvmDsl.eXor acc (nibS (i + 1))) a) (G, st) =
      some (G, xs.foldl (fun acc i => acc ^^^ nib G (val G 0x4a0) (i + 1)) v :: st)
  | [], a, v, _, ha, st => ha st
  | x :: xs, a, v, hx, ha, st => by
    simp only [List.foldl_cons]
    refine fold_run cd G xs _ _ (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (fun st' => ?_) st
    simp only [EvmDsl.eXor, EvmDsl.binOp, EvmDsl.seqList, prun]
    rw [nibS_run _ _ _ _ (hx x (by simp)), Option.bind_some, ha, Option.bind_some]
    rfl

theorem bind_run (cd : Bytes) (G : Nat → UInt8) (st : List Nat) :
    prun cd bindS (G, st) = some (G, projV G (val G 0x4a0) :: st) :=
  fold_run cd G _ _ _ (by simp; omega) (fun st => nibS_run cd G st 0 (by decide)) st

theorem pstep_cdl (cd : Bytes) (F : Nat → UInt8) (a : Nat) (st : List Nat) :
    pstep cd (.coreOp 0x35) (F, a :: st) = some (F, Bytes.toNat (cd.sliceD a 32 0) :: st) := rfl

/-- The word `CALLDATALOAD` reads at `a`. -/
def cdw (cd : Bytes) (a : Nat) : Nat := Bytes.toNat (cd.sliceD a 32 0)

theorem cdw_lt (cd : Bytes) (a : Nat) : cdw cd a < 2 ^ 256 := by
  have := Bytes.toNat_lt (cd.sliceD a 32 0)
  rwa [show (cd.sliceD a 32 0).length = 32 by simp [List.sliceD]] at this

theorem load_run (cd : Bytes) (F : Nat → UInt8) :
    prun cd (putS 0x4a0 (EvmDsl.eCalldataLoad (ldS 0x400))) (F, []) =
      some (upd F 0x4a0 (word (cdw cd (val F 0x400))), []) := by
  refine putS_run cd F 0x4a0 (by decide) _ _ ?_
  simp only [EvmDsl.eCalldataLoad, EvmDsl.unOp, prun, ldS_run cd F 0x400 (by decide), Option.bind_some,
    pstep_cdl, cdw]

theorem store_run (cd : Bytes) (G : Nat → UInt8) :
    prun cd (EvmDsl.mstore (ldS 0x420) bindS) (G, []) =
      some (upd G (val G 0x420) (word (projV G (val G 0x4a0))), []) := by
  simp only [EvmDsl.mstore, EvmDsl.seqList, prun_seq, bind_run, Option.bind_some]
  rw [ldS_run' cd G 0x420]
  simp only [Option.bind_some, prun, pstep_mstore]

theorem nib_addr (W j : Nat) (hj : j < 16) :
    0x5000 ≤ (0x5000 + 512 * j + ((W >>> (shiftOf j - 5)) &&& 480)) % 2 ^ 256 ∧
      (0x5000 + 512 * j + ((W >>> (shiftOf j - 5)) &&& 480)) % 2 ^ 256 + 32 ≤ 0x7000 := by
  have := Nat.and_le_right (n := W >>> (shiftOf j - 5)) (m := 480)
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem projV_congr {G H : Nat → UInt8} (W : Nat) (h : ∀ k, 0x5000 ≤ k → k < 0x7000 → G k = H k) :
    projV G W = projV H W := by
  have hn : ∀ j, j < 16 → nib G W j = nib H W j := fun j hj => by
    obtain ⟨a1, a2⟩ := nib_addr W j hj
    exact val_congr fun k h1 h2 => h k (by omega) (by omega)
  unfold projV
  rw [hn 0 (by decide)]
  have : ∀ (xs : List Nat) (v : Nat), (∀ x ∈ xs, x + 1 < 16) →
      xs.foldl (fun acc i => acc ^^^ nib G W (i + 1)) v = xs.foldl (fun acc i => acc ^^^ nib H W (i + 1)) v := by
    intro xs
    induction xs with
    | nil => intro _ _; rw [List.foldl_nil, List.foldl_nil]
    | cons x xs ih =>
      intro v hx
      simp only [List.foldl_cons]
      rw [hn (x + 1) (hx x (by simp)), ih _ (fun y hy => hx y (List.mem_cons_of_mem _ hy))]
  exact this _ _ (fun x hx => by rw [List.mem_range] at hx; omega)

theorem projV_lt (G : Nat → UInt8) (W : Nat) : projV G W < 2 ^ 256 := by
  unfold projV
  have : ∀ (xs : List Nat) (v : Nat), v < 2 ^ 256 →
      xs.foldl (fun acc i => acc ^^^ nib G W (i + 1)) v < 2 ^ 256 := by
    intro xs
    induction xs with
    | nil => intro v hv; exact hv
    | cons x xs ih => intro v hv; exact ih _ (Nat.xor_lt_two_pow hv (val_lt _ _))
  exact this _ _ (val_lt _ _)

section Loop
variable (F0 : Nat → UInt8) (cd : Bytes) (sb words : Nat)
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

/-- After `i` statement words: their registers from `2 + sb / 24` on hold `projV`, every other
byte from `0x4e0` on is `F0`'s. -/
structure PubAt (F : Nat → UInt8) (i : Nat) : Prop where
  frame : ∀ k, 0x4e0 ≤ k → (k < regAt (2 + sb / 24) ∨ regAt (2 + sb / 24 + i) ≤ k) → F k = F0 k
  done : ∀ i', i' < i → val F (regAt (2 + sb / 24 + i')) = projV F0 (cdw cd (sb + 8 * i'))
  pos : val F 0x400 = sb + 8 * i
  dst : val F 0x420 = regAt (2 + sb / 24 + i)
  hi : i ≤ words

theorem PubAt.next {F : Nat → UInt8} {i : Nat} (h : PubAt F0 cd sb words F i) (hi : i < words)
    (hq : 2 + sb / 24 + words ≤ 379) (hfb : sb + 8 * words < 2 ^ 256) :
    PubAt F0 cd sb words
      (bump (bump (upd (upd F 0x4a0 (word (cdw cd (val F 0x400))))
          (val (upd F 0x4a0 (word (cdw cd (val F 0x400)))) 0x420)
          (word (projV (upd F 0x4a0 (word (cdw cd (val F 0x400))))
            (val (upd F 0x4a0 (word (cdw cd (val F 0x400)))) 0x4a0)))) 0x400 8) 0x420 32) (i + 1) := by
  have rge := regAt_ge (2 + sb / 24 + i)
  have rlt : regAt (2 + sb / 24 + i) + 32 ≤ 0x5000 := by unfold regAt regBase; omega
  have ap (H : Nat → UInt8) (a q v : Nat) (hq : q + 32 ≤ a ∨ a + 32 ≤ q) : val (upd H a (word v)) q = val H q :=
    val_upd_apart _ _ (word_length _) hq
  have e4a0 : val (upd F 0x4a0 (word (cdw cd (val F 0x400)))) 0x4a0 = cdw cd (val F 0x400) :=
    val_word _ _ (cdw_lt _ _)
  have e420 : val (upd F 0x4a0 (word (cdw cd (val F 0x400)))) 0x420 = regAt (2 + sb / 24 + i) := by
    rw [ap _ _ _ _ (by omega)]; exact h.dst
  have hpj : projV (upd F 0x4a0 (word (cdw cd (val F 0x400)))) (cdw cd (val F 0x400)) =
      projV F0 (cdw cd (sb + 8 * i)) := by
    rw [h.pos]
    refine projV_congr _ fun k h1 h2 => ?_
    rw [up_apart _ _ _ _ (by omega)]; exact h.frame k (by omega) (by right; omega)
  rw [e4a0, e420, hpj]
  let G := upd (upd F 0x4a0 (word (cdw cd (val F 0x400)))) (regAt (2 + sb / 24 + i))
    (word (projV F0 (cdw cd (sb + 8 * i))))
  have g400 : val G 0x400 = sb + 8 * i := by
    show val (upd _ _ _) _ = _; rw [ap _ _ _ _ (by omega), ap _ _ _ _ (by omega)]; exact h.pos
  have g420 : val G 0x420 = regAt (2 + sb / 24 + i) := by
    show val (upd _ _ _) _ = _; rw [ap _ _ _ _ (by omega), ap _ _ _ _ (by omega)]; exact h.dst
  unfold bump
  rw [g400, Nat.mod_eq_of_lt (by omega), ap _ _ _ _ (by omega), g420,
    Nat.mod_eq_of_lt (by unfold regAt regBase; omega)]
  refine ⟨fun k h1 h2 => ?_, fun i' hi' => ?_, ?_, ?_, by omega⟩
  · rw [up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega)]
    show upd (upd F _ _) _ _ k = _
    rw [up_apart _ _ _ _ (by unfold regAt at *; omega), up_apart _ _ _ _ (by omega)]
    exact h.frame k h1 (by unfold regAt at *; omega)
  · have := regAt_ge (2 + sb / 24 + i')
    rw [ap _ _ _ _ (by omega), ap _ _ _ _ (by omega)]
    by_cases e : i' = i
    · subst e; show val (upd _ _ _) _ = _; rw [val_word _ _ (projV_lt _ _)]
    · show val (upd _ _ _) _ = _
      rw [ap _ _ _ _ (by unfold regAt; omega), ap _ _ _ _ (by omega)]; exact h.done i' (by omega)
  · rw [ap _ _ _ _ (by omega), val_word _ _ (by omega)]; omega
  · rw [val_word _ _ (by unfold regAt regBase; omega)]; unfold regAt; omega

/-- **The statement projection, at the memory level**: `publicWords sb (sb + 8 words)` writes
into register `2 + sb / 24 + i`, for each `i < words`, `projV` of the call-data word at
`sb + 8 i` over the tables of `F0`, and keeps every other byte from `0x4e0` on. -/
theorem public_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hq : 2 + sb / 24 + words ≤ 379)
    (hfb : sb + 8 * words < 2 ^ 256) :
    EvmHoare fns ctx rank hidden (Line w F0 [])
      (fun s => ∃ F, Line w F [] s ∧ PubAt F0 ctx.calldata sb words F words) R
      (P3NativeOrdinary.publicWords sb (sb + 8 * words)) := by
  rw [publicWords_eq]
  have hreg : P3NativeOrdinary.reg (2 + sb / 24) < 2 ^ 256 := by
    unfold P3NativeOrdinary.reg P3NativeOrdinary.regs; omega
  have e1 := putS_run ctx.calldata F0 0x400 (by decide) _ _ (prun_pushNat ctx.calldata sb F0 [])
  let F1 := upd F0 0x400 (word (sb % 2 ^ 256))
  have e2 := putS_run ctx.calldata F1 0x420 (by decide) _ _
    (prun_pushNat ctx.calldata (P3NativeOrdinary.reg (2 + sb / 24)) F1 [])
  let F2 := upd F1 0x420 (word (P3NativeOrdinary.reg (2 + sb / 24) % 2 ^ 256))
  have pub0 : PubAt F0 ctx.calldata sb words F2 0 := by
    refine ⟨fun k h1 h2 => ?_, fun i' hi' => absurd hi' (by omega), ?_, ?_, by omega⟩
    · show upd F1 _ _ k = _; rw [up_apart _ _ _ _ (by omega)]
      show upd F0 _ _ k = _; rw [up_apart _ _ _ _ (by omega)]
    · show val (upd F1 _ _) _ = _; rw [val_upd_apart _ _ (word_length _) (by omega)]
      show val (upd F0 _ _) _ = _; rw [val_word _ _ (Nat.mod_lt _ (by decide)), Nat.mod_eq_of_lt (by omega)]
      rfl
    · show val (upd F1 _ _) _ = _
      rw [val_word _ _ (Nat.mod_lt _ (by decide)), Nat.mod_eq_of_lt hreg, regAt_eq]; rfl
  have loop : EvmHoare fns ctx rank hidden (fun s => ∃ F i, Line w F [] s ∧ PubAt F0 ctx.calldata sb words F i)
      (fun s => ∃ F, Line w F [] s ∧ PubAt F0 ctx.calldata sb words F words) R
      (.whileNz (EvmDsl.eLt (ldS 0x400) (EvmDsl.pushNat (sb + 8 * words))) pubBody) := by
    refine hoare_while hR hE
      (Ib := fun s => ∃ F i, Line w F [] s ∧ PubAt F0 ctx.calldata sb words F i ∧ i < words)
      (fun s t' ⟨F, i, hs, ha⟩ k e => ⟨F, i, line_stable w F [] s t' hs k e, ha⟩) ?_ ?_
    · refine hoare_ex fun F => hoare_ex fun i => ?_
      intro s ⟨hs, ha⟩
      have := ha.hi
      refine cond_branch hR (ltN_run ctx.calldata F 0x400 _ (by decide) hfb)
        (fun hc t' ht => ⟨F, i, ht, ha, ?_⟩) (fun hc t' ht => ⟨F, ht, ?_⟩) s hs
      · rw [ha.pos] at hc
        exact Classical.byContradiction fun hn => hc (by rw [if_neg (by omega)])
      · rw [ha.pos] at hc
        have : i = words := Classical.byContradiction fun hn => by
          rw [if_pos (by omega)] at hc; exact absurd hc (by decide)
        subst this; exact ha
    · refine hoare_ex fun F => hoare_ex fun i => ?_
      intro s ⟨hs, ha, hi⟩
      let G1 := upd F 0x4a0 (word (cdw ctx.calldata (val F 0x400)))
      let G2 := upd G1 (val G1 0x420) (word (projV G1 (val G1 0x4a0)))
      exact (hoare_seq (prun_sound hR _ (load_run ctx.calldata F))
        (hoare_seq (prun_sound hR _ (store_run ctx.calldata G1))
          (hoare_seq (prun_sound hR _ (incS_run ctx.calldata G2 0x400 8 (by decide) []))
            (Tactics.hoare_weaken (fun _ h => h)
              (fun t' ht => ⟨_, i + 1, ht, ha.next F0 ctx.calldata sb words hi hq hfb⟩) (fun _ h => h)
              (prun_sound hR _ (incS_run ctx.calldata (bump G2 0x400 8) 0x420 32 (by decide) [])))))) s hs
  exact hoare_seq (prun_sound hR _ e1) (hoare_seq (prun_sound hR _ e2)
    (Tactics.hoare_weaken (fun u hu => ⟨F2, 0, hu, pub0⟩) (fun _ h => h) (fun _ h => h) loop))

#assert_std_axioms public_spec

end Loop

/-! ## What a statement word projects to -/

theorem sel_split (ws : Nat → Nat) (n : Nat) : ∀ m x,
    sel ws (n + m) x = sel ws n x ^^^ sel (fun k => ws (n + k)) m (x >>> n)
  | 0, x => by simp [sel]
  | m + 1, x => by
    show sel ws (n + m) x ^^^ _ = sel ws n x ^^^ (sel (fun k => ws (n + k)) m (x >>> n) ^^^ _)
    rw [sel_split ws n m x, Nat.testBit_shiftRight, Nat.xor_assoc]; rfl

theorem sel_mod (ws : Nat → Nat) (x : Nat) : sel ws 4 (x % 16) = sel ws 4 x :=
  sel_congr ws 4 fun k hk => by
    rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]; simp [hk]

theorem testBit_480 (i : Nat) : Nat.testBit 480 i = decide (5 ≤ i ∧ i < 9) := by
  by_cases h : i < 9
  · have key : ∀ k : Fin 9, Nat.testBit 480 k.val = decide (5 ≤ k.val ∧ k.val < 9) := by decide
    exact key ⟨i, h⟩
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (480 : Nat) < 2 ^ 9)
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp; omega

theorem and_480 (W s : Nat) (hs : 5 ≤ s) : (W >>> (s - 5)) &&& 480 = 32 * ((W >>> s) % 16) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_480, Nat.mul_comm, show (32 : Nat) = 2 ^ 5 from rfl, Nat.testBit_mul_two_pow,
    show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases h1 : 5 ≤ i
  · rw [show s - 5 + i = s + (i - 5) by omega]
    by_cases h2 : i < 9
    · simp [h1, h2, show i - 5 < 4 by omega]
    · simp [h1, h2, show ¬ i - 5 < 4 by omega]
  · simp [h1]

/-- Bit `k` of a big-endian byte string: bit `k % 8` of byte `k / 8` from the end. -/
theorem testBit_toNat : ∀ (l : Bytes) (k : Nat),
    (Bytes.toNat l).testBit k = (l.reverse.getD (k / 8) 0).toNat.testBit (k % 8)
  | [], k => by rw [show Bytes.toNat [] = 0 from rfl]; simp
  | b :: bs, k => by
    rw [toNat_cons', Nat.mul_comm, show (256 : Nat) ^ bs.length = 2 ^ (8 * bs.length) by
      rw [Nat.pow_mul]]
    have hlt : Bytes.toNat bs < 2 ^ (8 * bs.length) := by
      have := Bytes.toNat_lt bs; rw [Nat.pow_mul]; exact this
    rw [Nat.testBit_two_pow_mul_add _ hlt, List.reverse_cons, List.getD_eq_getElem?_getD]
    by_cases hk : k < 8 * bs.length
    · rw [ite_eq_left hk, testBit_toNat bs k, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp; omega)]
    · rw [ite_eq_right hk, List.getElem?_append_right (by simp; omega)]
      simp only [List.length_reverse]
      by_cases h8 : k / 8 = bs.length
      · rw [h8, Nat.sub_self]; simp; congr 1; omega
      · rw [List.getElem?_eq_none (by simp; omega)]
        have : b.toNat < 2 ^ 8 := b.toNat_lt
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega)))]
        simp

theorem sliceD_get (cd : Bytes) : ∀ (n a i : Nat), i < n → (cd.sliceD a n 0)[i]? = some (cd.getD (a + i) 0)
  | 0, _, _, h => absurd h (by omega)
  | n + 1, a, i, h => by
    rw [List.sliceD_succ]
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.getElem?_cons_succ, sliceD_get cd n (a + 1) i (by omega), Nat.add_assoc, Nat.add_comm 1 i]

/-- Call-data bytes `a ..< a + 8` hold `x` little-endian. -/
def Le8 (cd : Bytes) (a x : Nat) : Prop := ∀ m, m < 8 → cd.getD (a + m) 0 = UInt8.ofNat (x >>> (8 * m))

theorem cdw_nibble {cd : Bytes} {a x : Nat} (h : Le8 cd a x) (j : Nat) (hj : j < 16) :
    (cdw cd a >>> shiftOf j) % 16 = (x >>> (4 * j)) % 16 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hi : i < 4
  · simp only [hi, decide_true, Bool.true_and]
    unfold cdw
    have hl : (cd.sliceD a 32 0).length = 32 := by simp [List.sliceD]
    rw [testBit_toNat, List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [hl]; unfold shiftOf; omega), hl]
    rw [sliceD_get cd 32 a _ (by unfold shiftOf; omega), Option.getD_some,
      show 32 - 1 - (shiftOf j + i) / 8 = j / 2 by unfold shiftOf; omega, h _ (by omega),
      UInt8.toNat_ofNat', Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, decide_eq_true (by unfold shiftOf; omega), Bool.true_and]
    congr 1; unfold shiftOf; omega
  · simp [hi]

section Meaning
variable {G : Nat → UInt8} {wt : Nat → Nat}

/-- The sixteen tables at `0x5000` hold, at entry `e` of table `j`, the XOR of the weights
`wt (4 j + k)` over the bits `k` of `e`. -/
def Tables (G : Nat → UInt8) (wt : Nat → Nat) : Prop :=
  ∀ j e, j < 16 → e < 16 → val G (0x5000 + 512 * j + 32 * e) = sel (fun k => wt (4 * j + k)) 4 e

theorem nib_tab (htab : Tables G wt) (W j : Nat) (hj : j < 16) :
    nib G W j = sel (fun k => wt (4 * j + k)) 4 ((W >>> shiftOf j) % 16) := by
  have := Nat.mod_lt (W >>> shiftOf j) (show 16 > 0 by decide)
  unfold nib
  rw [and_480 W (shiftOf j) (by unfold shiftOf; omega), Nat.mod_eq_of_lt (by omega), htab j _ hj this]

/-- **The projection of a statement word**: over tables built from the weights `wt`, `projV` of
the call-data word whose first eight bytes hold `x` little-endian is the XOR of `wt b` over the
bits `b < 64` of `x`. -/
theorem projV_sel (htab : Tables G wt) {cd : Bytes} {a x : Nat} (h : Le8 cd a x) :
    projV G (cdw cd a) = sel wt 64 x := by
  have nib' : ∀ j, j < 16 → nib G (cdw cd a) j = sel (fun k => wt (4 * j + k)) 4 (x >>> (4 * j)) :=
    fun j hj => by rw [nib_tab htab _ j hj, cdw_nibble h j hj, sel_mod]
  have key : ∀ J, J ≤ 15 → (List.range J).foldl (fun acc i => acc ^^^ nib G (cdw cd a) (i + 1))
      (nib G (cdw cd a) 0) = sel wt (4 * (J + 1)) x := by
    intro J
    induction J with
    | zero =>
      intro _
      rw [List.range_zero, List.foldl_nil, nib' 0 (by decide), show 4 * (0 + 1) = 0 + 4 from rfl,
        sel_split wt 0 4 x]
      simp [sel]
    | succ J ih =>
      intro hJ
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
        nib' (J + 1) (by omega), show 4 * (J + 1 + 1) = 4 * (J + 1) + 4 by omega, sel_split]
  exact key 15 (by decide)

end Meaning

#assert_std_axioms projV_sel

end Dreggference.Evm.P3OrdinaryPublic
