-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3OrdinaryPrefix

/-!
# The nibble tables of the statement projection

`P3NativeOrdinary.buildPart start half` writes eight tables of sixteen words at
`0x5000 + 4096 half + 512 t`. Entry `e` of table `t` is the XOR of the words of registers
`start + 4 t + k` over the bits `k < 4` set in `e` (`sel`). `buildPart_spec` proves it, with
every byte from `0x4e0` on outside the 4096 written bytes unchanged.
-/

namespace Dreggference.Evm.P3OrdinaryNibble
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.P3OrdinaryProg (put_run pstep_mload pstep_mstore)
open Dreggference.Evm.P3OrdinaryTape (regBase)
open Dreggference.Evm.P3WideTimes (word word_length)
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq)
set_option autoImplicit false

/-! ## The XOR of selected words -/

/-- The XOR of `ws k` over the bits `k < n` set in `e`. -/
def sel (ws : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, e => sel ws n e ^^^ (if e.testBit n then ws n else 0)

theorem sel_congr (ws : Nat → Nat) : ∀ (n : Nat) {e e' : Nat}, (∀ k, k < n → e.testBit k = e'.testBit k) →
    sel ws n e = sel ws n e'
  | 0, _, _, _ => rfl
  | n + 1, e, e', h => by
    simp only [sel]; rw [sel_congr ws n (fun k hk => h k (by omega)), h n (by omega)]

theorem sel_low (ws : Nat → Nat) (n : Nat) {e : Nat} (he : e < 2 ^ n) : sel ws (n + 1) e = sel ws n e := by
  simp only [sel, Nat.testBit_lt_two_pow he, Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]

theorem sel_high (ws : Nat → Nat) (n : Nat) {e : Nat} (he : e < 2 ^ n) :
    sel ws (n + 1) (2 ^ n + e) = ws n ^^^ sel ws n e := by
  simp only [sel, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow he, Bool.not_false, ↓reduceIte]
  rw [sel_congr ws n (e' := e) (fun k hk => Nat.testBit_two_pow_add_gt hk e), Nat.xor_comm]

theorem sel_lt (ws : Nat → Nat) (hw : ∀ k, ws k < 2 ^ 256) : ∀ n e, sel ws n e < 2 ^ 256
  | 0, _ => by simp [sel]
  | n + 1, e => by
    simp only [sel]
    exact Nat.xor_lt_two_pow (sel_lt ws hw n e) (by split; exact hw n; simp)

/-! ## The loops as written -/

def ldS (a : Nat) : EvmStmt := EvmDsl.eMload (EvmDsl.pushNat a)
def putS (a : Nat) (v : EvmStmt) : EvmStmt := EvmDsl.mstore (EvmDsl.pushNat a) v
def incS (a k : Nat) : EvmStmt := putS a (EvmDsl.eAdd (ldS a) (EvmDsl.pushNat k))

def innerBody (s : Nat) : EvmStmt :=
  .seq (EvmDsl.mstore (EvmDsl.eAdd (ldS 0x400) (EvmDsl.pushNat s))
      (EvmDsl.eXor (ldS 0x4a0) (EvmDsl.eMload (ldS 0x400))))
    (incS 0x400 32)

def stepS (s : Nat) : EvmStmt :=
  .seq (putS 0x4a0 (EvmDsl.eMload (ldS 0x460)))
    (.seq (incS 0x460 32)
      (.seq (putS 0x4c0 (EvmDsl.eAdd (ldS 0x480) (EvmDsl.pushNat s)))
        (.seq (putS 0x400 (ldS 0x480))
          (.whileNz (EvmDsl.eLt (ldS 0x400) (ldS 0x4c0)) (innerBody s)))))

def outerBody : EvmStmt :=
  .seq (EvmDsl.mstore (ldS 0x480) (EvmDsl.pushNat 0))
    (.seq (.seq (stepS 32) (.seq (stepS 64) (.seq (stepS 128) (stepS 256)))) (incS 0x480 512))

theorem buildPart_eq (start half : Nat) : P3NativeOrdinary.buildPart start half =
    .seq (putS 0x460 (EvmDsl.pushNat (P3NativeOrdinary.reg start)))
      (.seq (putS 0x480 (EvmDsl.pushNat (0x5000 + half * 4096)))
        (.whileNz (EvmDsl.eLt (ldS 0x480) (EvmDsl.pushNat (0x5000 + (half + 1) * 4096))) outerBody)) := rfl

theorem pstep_add (cd : Bytes) (F : Nat → UInt8) (a b : Nat) (st : List Nat) :
    pstep cd (.coreOp 0x01) (F, a :: b :: st) = some (F, (a + b) % 2 ^ 256 :: st) := rfl
theorem pstep_xor (cd : Bytes) (F : Nat → UInt8) (a b : Nat) (st : List Nat) :
    pstep cd (.coreOp 0x18) (F, a :: b :: st) = some (F, (a ^^^ b) :: st) := rfl
theorem pstep_lt (cd : Bytes) (F : Nat → UInt8) (a b : Nat) (st : List Nat) :
    pstep cd (.coreOp 0x10) (F, a :: b :: st) = some (F, (if a < b then 1 else 0) :: st) := rfl

/-- The update `inc a k` makes. -/
def bump (G : Nat → UInt8) (a k : Nat) : Nat → UInt8 := upd G a (word ((val G a + k) % 2 ^ 256))

theorem incS_run (cd : Bytes) (G : Nat → UInt8) (a k : Nat) (ha : a < 2 ^ 256) (st : List Nat) :
    prun cd (incS a k) (G, st) = some (bump G a k, st) := by
  simp only [incS, putS, ldS, EvmDsl.mstore, EvmDsl.eAdd, EvmDsl.binOp, EvmDsl.eMload, EvmDsl.unOp,
    EvmDsl.seqList, prun, prun_pushNat, Option.bind_some, pstep_mload, pstep_mstore, pstep_add,
    Nat.mod_eq_of_lt ha, bump, Nat.add_comm k, Nat.add_mod_mod]

theorem inner_run (cd : Bytes) (F : Nat → UInt8) (s : Nat) (hs : s < 2 ^ 256) :
    prun cd (innerBody s) (F, []) =
      some (bump (upd F ((s + val F 0x400) % 2 ^ 256) (word (val F 0x4a0 ^^^ val F (val F 0x400))))
        0x400 32, []) := by
  simp only [innerBody, ldS, EvmDsl.mstore, EvmDsl.eAdd, EvmDsl.eXor, EvmDsl.binOp, EvmDsl.eMload,
    EvmDsl.unOp, EvmDsl.seqList, prun, prun_pushNat, Option.bind_some, pstep_mload, pstep_mstore,
    pstep_add, pstep_xor, Nat.mod_eq_of_lt hs]
  rw [incS_run _ _ _ _ (by decide), show (1024 : Nat) % 2 ^ 256 = 1024 from rfl,
    show (1184 : Nat) % 2 ^ 256 = 1184 from rfl, Nat.add_comm s]

theorem lt_run (cd : Bytes) (F : Nat → UInt8) (a b : Nat) (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    prun cd (EvmDsl.eLt (ldS a) (ldS b)) (F, []) = some (F, [if val F a < val F b then 1 else 0]) := by
  simp only [ldS, EvmDsl.eLt, EvmDsl.binOp, EvmDsl.eMload, EvmDsl.unOp, EvmDsl.seqList, prun,
    prun_pushNat, Option.bind_some, pstep_mload, pstep_lt, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ltN_run (cd : Bytes) (F : Nat → UInt8) (a N : Nat) (ha : a < 2 ^ 256) (hN : N < 2 ^ 256) :
    prun cd (EvmDsl.eLt (ldS a) (EvmDsl.pushNat N)) (F, []) = some (F, [if val F a < N then 1 else 0]) := by
  simp only [ldS, EvmDsl.eLt, EvmDsl.binOp, EvmDsl.eMload, EvmDsl.unOp, EvmDsl.seqList, prun,
    prun_pushNat, Option.bind_some, pstep_mload, pstep_lt, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hN]

theorem putS_run (cd : Bytes) (G : Nat → UInt8) (a : Nat) (ha : a < 2 ^ 256) (v : EvmStmt) (x : Nat)
    (hv : prun cd v (G, []) = some (G, [x])) :
    prun cd (putS a v) (G, []) = some (upd G a (word x), []) := by
  simp only [putS, EvmDsl.mstore, EvmDsl.seqList, prun, hv, Option.bind_some, prun_pushNat,
    Nat.mod_eq_of_lt ha, pstep_mstore]

theorem ldS_run (cd : Bytes) (G : Nat → UInt8) (a : Nat) (ha : a < 2 ^ 256) :
    prun cd (ldS a) (G, []) = some (G, [val G a]) := by
  simp only [ldS, EvmDsl.eMload, EvmDsl.unOp, prun, prun_pushNat, Option.bind_some, pstep_mload,
    Nat.mod_eq_of_lt ha]

theorem ldldS_run (cd : Bytes) (G : Nat → UInt8) (a : Nat) (ha : a < 2 ^ 256) :
    prun cd (EvmDsl.eMload (ldS a)) (G, []) = some (G, [val G (val G a)]) := by
  simp only [ldS, EvmDsl.eMload, EvmDsl.unOp, prun, prun_pushNat, Option.bind_some, pstep_mload,
    Nat.mod_eq_of_lt ha]

theorem addS_run (cd : Bytes) (G : Nat → UInt8) (a k : Nat) (ha : a < 2 ^ 256) (hk : k < 2 ^ 256) :
    prun cd (EvmDsl.eAdd (ldS a) (EvmDsl.pushNat k)) (G, []) = some (G, [(val G a + k) % 2 ^ 256]) := by
  simp only [ldS, EvmDsl.eAdd, EvmDsl.binOp, EvmDsl.eMload, EvmDsl.unOp, EvmDsl.seqList, prun,
    prun_pushNat, Option.bind_some, pstep_mload, pstep_add, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk,
    Nat.add_comm k]

theorem prun_seq (cd : Bytes) (a b : EvmStmt) (σ : PS) : prun cd (.seq a b) σ = (prun cd a σ).bind (prun cd b) :=
  rfl

/-! ## The invariants -/

section Build
variable (F0 : Nat → UInt8) (start half : Nat)

/-- The first byte of the tables of `half`. -/
def base : Nat := 0x5000 + half * 4096

/-- The four words table `t` combines. -/
def ws (t : Nat) : Nat → Nat := fun k => val F0 (regAt (start + 4 * t + k))

/-- Tables below `t` built, every other byte from `0x4e0` on as in `F0`, `tabPos` at table `t`. -/
structure Base (F : Nat → UInt8) (t : Nat) : Prop where
  frame : ∀ k, 0x4e0 ≤ k → (k < base half ∨ base half + 4096 ≤ k) → F k = F0 k
  done : ∀ t', t' < t → ∀ e, e < 16 → val F (base half + 512 * t' + 32 * e) = sel (ws F0 start t') 4 e
  tab : val F 0x480 = base half + 512 * t

theorem up_apart (H : Nat → UInt8) (a v k : Nat) (hk : k < a ∨ a + 32 ≤ k) : upd H a (word v) k = H k :=
  upd_apart H a (word v) (by rw [word_length]; exact hk)

theorem Base.slot {F : Nat → UInt8} {t : Nat} (h : Base F0 start half F t) (hh : half ≤ 1) (a v : Nat)
    (ha : 0x400 ≤ a ∧ a + 32 ≤ 0x480 ∨ 0x4a0 ≤ a ∧ a + 32 ≤ 0x4e0) :
    Base F0 start half (upd F a (word v)) t := by
  have hb : 0x5000 ≤ base half := by unfold base; omega
  refine ⟨fun k h1 h2 => by rw [up_apart _ _ _ _ (by omega)]; exact h.frame k h1 h2,
    fun t' ht' e he => ?_, by rw [val_upd_apart _ _ (word_length _) (by omega)]; exact h.tab⟩
  rw [val_upd_apart _ _ (word_length _) (by omega)]; exact h.done t' ht' e he

theorem Base.entry {F : Nat → UInt8} {t : Nat} (h : Base F0 start half F t) (ht : t < 8) (e v : Nat)
    (he : e < 16) : Base F0 start half (upd F (base half + 512 * t + 32 * e) (word v)) t := by
  have hb : 0x5000 ≤ base half := by unfold base; omega
  refine ⟨fun k h1 h2 => by rw [up_apart _ _ _ _ (by omega)]; exact h.frame k h1 h2,
    fun t' ht' e' he' => ?_, by rw [val_upd_apart _ _ (word_length _) (by omega)]; exact h.tab⟩
  rw [val_upd_apart _ _ (word_length _) (by omega)]; exact h.done t' ht' e' he'

/-- Table `t` built for its first `n` words. -/
structure TabAt (F : Nat → UInt8) (t n : Nat) : Prop where
  bas : Base F0 start half F t
  ht : t < 8
  hn : n ≤ 4
  inp : val F 0x460 = regAt (start + 4 * t + n)
  ent : ∀ e, e < 2 ^ n → val F (base half + 512 * t + 32 * e) = sel (ws F0 start t) n e

/-- Inside the doubling loop for word `n`: `m` new entries written. -/
structure InnerAt (F : Nat → UInt8) (t n m : Nat) : Prop where
  bas : Base F0 start half F t
  ht : t < 8
  hn : n < 4
  inp : val F 0x460 = regAt (start + 4 * t + n + 1)
  wsl : val F 0x4a0 = ws F0 start t n
  bnd : val F 0x4c0 = base half + 512 * t + 32 * 2 ^ n
  pos : val F 0x400 = base half + 512 * t + 32 * m
  hm : m ≤ 2 ^ n
  low : ∀ e, e < 2 ^ n → val F (base half + 512 * t + 32 * e) = sel (ws F0 start t) n e
  high : ∀ e, e < m → val F (base half + 512 * t + 32 * (2 ^ n + e)) = sel (ws F0 start t) (n + 1) (2 ^ n + e)

theorem pow_le (n : Nat) (hn : n < 4) : 2 ^ n ≤ 8 := by
  have : 2 ^ n ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
  simpa using this

theorem InnerAt.next {F : Nat → UInt8} {t n m : Nat} (hh : half ≤ 1) (h : InnerAt F0 start half F t n m)
    (hm : m < 2 ^ n) :
    InnerAt F0 start half (P3OrdinaryNibble.bump (upd F ((32 * 2 ^ n + val F 0x400) % 2 ^ 256)
      (word (val F 0x4a0 ^^^ val F (val F 0x400)))) 0x400 32) t n (m + 1) := by
  have hb : 0x5000 ≤ base half ∧ base half ≤ 0x6000 := by unfold base; omega
  have hp := pow_le n h.hn
  have ht := h.ht
  have hpos := h.pos
  have e1 : (32 * 2 ^ n + val F 0x400) % 2 ^ 256 = base half + 512 * t + 32 * (2 ^ n + m) := by
    rw [hpos, Nat.mod_eq_of_lt (by omega)]; omega
  rw [e1]
  have hv : val F 0x4a0 ^^^ val F (val F 0x400) = sel (ws F0 start t) (n + 1) (2 ^ n + m) := by
    rw [h.wsl, hpos, h.low m hm, sel_high _ _ hm]
  rw [hv]
  let G := upd F (base half + 512 * t + 32 * (2 ^ n + m)) (word (sel (ws F0 start t) (n + 1) (2 ^ n + m)))
  have g400 : val G 0x400 = val F 0x400 := val_upd_apart _ _ (word_length _) (by omega)
  have bs := h.bas.entry F0 start half ht (2 ^ n + m) (sel (ws F0 start t) (n + 1) (2 ^ n + m)) (by omega)
  unfold P3OrdinaryNibble.bump
  rw [g400, hpos, Nat.mod_eq_of_lt (by omega)]
  have ap (q : Nat) (hq : q + 32 ≤ 0x400 ∨ 0x420 ≤ q) {H : Nat → UInt8} {v : Nat} : val (upd H 0x400 (word v)) q = val H q :=
    val_upd_apart _ _ (word_length _) (by omega)
  refine ⟨bs.slot F0 start half hh _ _ (by omega), ht, h.hn, ?_, ?_, ?_, ?_, by omega, fun e he => ?_,
    fun e he => ?_⟩
  · rw [ap _ (by omega), val_upd_apart _ _ (word_length _) (by omega), h.inp]
  · rw [ap _ (by omega), val_upd_apart _ _ (word_length _) (by omega), h.wsl]
  · rw [ap _ (by omega), val_upd_apart _ _ (word_length _) (by omega), h.bnd]
  · rw [val_word _ _ (by omega)]; omega
  · rw [ap _ (by omega), val_upd_apart _ _ (word_length _) (by omega), h.low e he]
  · rw [ap _ (by omega)]
    by_cases e' : e = m
    · subst e'; exact val_word _ _ (sel_lt _ (fun _ => val_lt _ _) _ _)
    · rw [val_upd_apart _ _ (word_length _) (by omega), h.high e (by omega)]

theorem InnerAt.close {F : Nat → UInt8} {t n : Nat} (h : InnerAt F0 start half F t n (2 ^ n)) :
    TabAt F0 start half F t (n + 1) := by
  refine ⟨h.bas, h.ht, h.hn, by rw [h.inp]; rfl, fun e he => ?_⟩
  by_cases hl : e < 2 ^ n
  · rw [h.low e hl, sel_low _ _ hl]
  · have := h.high (e - 2 ^ n) (by rw [Nat.pow_succ] at he; omega)
    rwa [show 2 ^ n + (e - 2 ^ n) = e by omega] at this

end Build

section Loops
variable (F0 : Nat → UInt8) (start half : Nat)
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem cond_branch {F : Nat → UInt8} {c : Nat} {Ib Q : Frame.State → Prop} {cond : EvmStmt}
    (hR : HaltOk R) (e : prun ctx.calldata cond (F, []) = some (F, [c]))
    (hb : c ≠ 0 → ∀ t, Line w F [] t → Ib t) (hq : c = 0 → ∀ t, Line w F [] t → Q t) :
    EvmHoare fns ctx rank hidden (Line w F []) (Branch Ib Q) R cond :=
  Tactics.hoare_weaken (fun _ h => h) (fun _ h => branch_of_line hb hq h) (fun _ h => h) (prun_sound hR _ e)

theorem inner_loop (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hh : half ≤ 1) (t n : Nat) :
    EvmHoare fns ctx rank hidden (fun s => ∃ F m, Line w F [] s ∧ InnerAt F0 start half F t n m)
      (fun s => ∃ F, Line w F [] s ∧ InnerAt F0 start half F t n (2 ^ n)) R
      (.whileNz (EvmDsl.eLt (ldS 0x400) (ldS 0x4c0)) (innerBody (32 * 2 ^ n))) := by
  refine hoare_while hR hE (Ib := fun s => ∃ F m, Line w F [] s ∧ InnerAt F0 start half F t n m ∧ m < 2 ^ n)
    (fun s t' ⟨F, m, hs, ha⟩ k e => ⟨F, m, line_stable w F [] s t' hs k e, ha⟩) ?_ ?_
  · refine hoare_ex fun F => hoare_ex fun m => ?_
    intro s ⟨hs, ha⟩
    refine cond_branch hR (lt_run ctx.calldata F 0x400 0x4c0 (by decide) (by decide))
      (fun hc t' ht => ⟨F, m, ht, ha, ?_⟩) (fun hc t' ht => ⟨F, ht, ?_⟩) s hs
    · rw [ha.pos, ha.bnd] at hc
      exact Classical.byContradiction fun hn => hc (by rw [if_neg (by omega)])
    · rw [ha.pos, ha.bnd] at hc
      have : m = 2 ^ n := Classical.byContradiction fun hn => by
        have := ha.hm; rw [if_pos (by omega)] at hc; exact absurd hc (by decide)
      subst this; exact ha
  · refine hoare_ex fun F => hoare_ex fun m => ?_
    intro s ⟨hs, ha, hm⟩
    have hp := pow_le n ha.hn
    exact Tactics.hoare_weaken (fun _ h => h) (fun t' ht => ⟨_, m + 1, ht, ha.next F0 start half hh hm⟩)
      (fun _ h => h) (prun_sound hR _ (inner_run ctx.calldata F (32 * 2 ^ n) (by omega))) s hs

theorem step_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hh : half ≤ 1) (hst : start + 32 ≤ 379)
    (t n : Nat) (hn : n < 4) :
    EvmHoare fns ctx rank hidden (fun s => ∃ F, Line w F [] s ∧ TabAt F0 start half F t n)
      (fun s => ∃ F, Line w F [] s ∧ TabAt F0 start half F t (n + 1)) R (stepS (32 * 2 ^ n)) := by
  refine hoare_ex fun F => ?_
  intro s ⟨hs, h⟩
  have hp := pow_le n hn
  have ht := h.ht
  have hb : 0x5000 ≤ base half ∧ base half ≤ 0x6000 := by unfold base; omega
  have rlt : regAt (start + 4 * t + n) + 32 ≤ 0x5000 := by unfold regAt regBase; omega
  have rge := regAt_ge (start + 4 * t + n)
  have hw : val F (val F 0x460) = ws F0 start t n := by
    rw [h.inp]; exact val_congr fun k h1 h2 => h.bas.frame k (by omega) (by omega)
  let G1 := upd F 0x4a0 (word (val F (val F 0x460)))
  let G2 := bump G1 0x460 32
  let G3 := upd G2 0x4c0 (word ((val G2 0x480 + 32 * 2 ^ n) % 2 ^ 256))
  let G4 := upd G3 0x400 (word (val G3 0x480))
  have ap (H : Nat → UInt8) (a q v : Nat) (hq : q + 32 ≤ a ∨ a + 32 ≤ q) : val (upd H a (word v)) q = val H q :=
    val_upd_apart _ _ (word_length _) hq
  have tab3 : val G3 0x480 = base half + 512 * t := by
    show val (upd G2 _ _) _ = _; rw [ap _ _ _ _ (by omega)]
    show val (upd G1 _ _) _ = _; rw [ap _ _ _ _ (by omega)]
    show val (upd F _ _) _ = _; rw [ap _ _ _ _ (by omega)]; exact h.bas.tab
  have tab2 : val G2 0x480 = base half + 512 * t := by
    have := tab3; show val G2 _ = _; rw [← this]; show _ = val (upd G2 _ _) _; rw [ap _ _ _ _ (by omega)]
  have inner0 : InnerAt F0 start half G4 t n 0 := by
    refine ⟨(((h.bas.slot F0 start half hh _ _ (by omega)).slot F0 start half hh _ _ (by omega)).slot F0 start
        half hh _ _ (by omega)).slot F0 start half hh _ _ (by omega), ht, hn, ?_, ?_, ?_, ?_, Nat.zero_le _,
      fun e he => ?_, fun e he => absurd he (by omega)⟩
    · show val (upd G3 _ _) _ = _; rw [ap _ _ _ _ (by omega)]
      show val (upd G2 _ _) _ = _; rw [ap _ _ _ _ (by omega)]
      show val (upd G1 _ _) _ = _
      rw [val_word _ _ (Nat.mod_lt _ (by decide)), ap _ _ _ _ (by omega), h.inp,
        Nat.mod_eq_of_lt (by unfold regAt regBase; omega)]
      unfold regAt; omega
    · show val (upd G3 _ _) _ = _; rw [ap _ _ _ _ (by omega)]
      show val (upd G2 _ _) _ = _; rw [ap _ _ _ _ (by omega)]
      show val (upd G1 _ _) _ = _; rw [ap _ _ _ _ (by omega)]
      show val (upd F _ _) _ = _; rw [val_word _ _ (val_lt _ _), hw]
    · show val (upd G3 _ _) _ = _; rw [ap _ _ _ _ (by omega)]
      show val (upd G2 _ _) _ = _; rw [val_word _ _ (Nat.mod_lt _ (by decide)), tab2,
        Nat.mod_eq_of_lt (by omega)]
    · show val (upd G3 _ _) _ = _; rw [val_word _ _ (val_lt _ _), tab3]; omega
    · show val (upd G3 _ _) _ = _; rw [ap _ _ _ _ (by omega)]
      show val (upd G2 _ _) _ = _; rw [ap _ _ _ _ (by omega)]
      show val (upd G1 _ _) _ = _; rw [ap _ _ _ _ (by omega)]
      show val (upd F _ _) _ = _; rw [ap _ _ _ _ (by omega)]
      exact h.ent e he
  have e1 := putS_run ctx.calldata F 0x4a0 (by decide) _ _ (ldldS_run ctx.calldata F 0x460 (by decide))
  have e2 := incS_run ctx.calldata G1 0x460 32 (by decide) []
  have e3 := putS_run ctx.calldata G2 0x4c0 (by decide) _ _
    (addS_run ctx.calldata G2 0x480 (32 * 2 ^ n) (by decide) (by omega))
  have e4 := putS_run ctx.calldata G3 0x400 (by decide) _ _ (ldS_run ctx.calldata G3 0x480 (by decide))
  exact hoare_seq (prun_sound hR _ e1) (hoare_seq (prun_sound hR _ e2) (hoare_seq (prun_sound hR _ e3)
    (hoare_seq (prun_sound hR _ e4) (Tactics.hoare_weaken (fun t' ht' => ⟨G4, 0, ht', inner0⟩)
      (fun t' ⟨G, ht', hg⟩ => ⟨G, ht', hg.close F0 start half⟩) (fun _ h => h)
      (inner_loop F0 start half hR hE hh t n))))) s hs

theorem mzero_run (cd : Bytes) (G : Nat → UInt8) :
    prun cd (EvmDsl.mstore (ldS 0x480) (EvmDsl.pushNat 0)) (G, []) = some (upd G (val G 0x480) (word 0), []) := by
  simp only [ldS, EvmDsl.mstore, EvmDsl.eMload, EvmDsl.unOp, EvmDsl.seqList, prun, prun_pushNat,
    Option.bind_some, pstep_mload, pstep_mstore]

/-- Between tables: tables below `t` built, `input` at register `start + 4 t`. -/
structure OutAt (F : Nat → UInt8) (t : Nat) : Prop where
  bas : Base F0 start half F t
  ht : t ≤ 8
  inp : val F 0x460 = regAt (start + 4 * t)

theorem outer_body (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hh : half ≤ 1) (hst : start + 32 ≤ 379)
    {F : Nat → UInt8} {t : Nat} (h : OutAt F0 start half F t) (ht : t < 8) :
    EvmHoare fns ctx rank hidden (Line w F [])
      (fun s => ∃ G, Line w G [] s ∧ OutAt F0 start half G (t + 1)) R outerBody := by
  have hb : 0x5000 ≤ base half ∧ base half ≤ 0x6000 := by unfold base; omega
  have tab := h.bas.tab
  have tab0 : TabAt F0 start half (upd F (val F 0x480) (word 0)) t 0 := by
    rw [tab]
    have := h.bas.entry F0 start half ht 0 0 (by decide)
    rw [Nat.mul_zero, Nat.add_zero] at this
    refine ⟨this, ht, by decide, ?_, fun e he => ?_⟩
    · rw [val_upd_apart _ _ (word_length _) (by omega), h.inp]; rfl
    · obtain rfl : e = 0 := by simpa using he
      rw [Nat.mul_zero, Nat.add_zero, val_word _ _ (by decide)]; rfl
  have steps : EvmHoare fns ctx rank hidden (fun s => ∃ G, Line w G [] s ∧ TabAt F0 start half G t 0)
      (fun s => ∃ G, Line w G [] s ∧ TabAt F0 start half G t 4) R
      (.seq (stepS 32) (.seq (stepS 64) (.seq (stepS 128) (stepS 256)))) :=
    hoare_seq (step_spec F0 start half hR hE hh hst t 0 (by decide))
      (hoare_seq (step_spec F0 start half hR hE hh hst t 1 (by decide))
        (hoare_seq (step_spec F0 start half hR hE hh hst t 2 (by decide))
          (step_spec F0 start half hR hE hh hst t 3 (by decide))))
  refine hoare_seq (Tactics.hoare_weaken (fun _ h => h) (fun s hs => ⟨_, hs, tab0⟩) (fun _ h => h)
    (prun_sound hR _ (mzero_run ctx.calldata F))) (hoare_seq steps ?_)
  refine hoare_ex fun G => ?_
  intro s ⟨hs, hg⟩
  refine Tactics.hoare_weaken (fun _ h => h) (fun u hu => ⟨_, hu, ?_⟩) (fun _ h => h)
    (prun_sound hR _ (incS_run ctx.calldata G 0x480 512 (by decide) [])) s hs
  have gtab := hg.bas.tab
  unfold bump
  rw [gtab, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨fun k h1 h2 => ?_, fun t' ht' e he => ?_, ?_⟩, by omega, ?_⟩
  · show upd G _ _ k = _
    rw [up_apart _ _ _ _ (by omega)]; exact hg.bas.frame k h1 h2
  · rw [val_upd_apart _ _ (word_length _) (by omega)]
    by_cases et : t' = t
    · subst et; exact hg.ent e (by simpa using he)
    · exact hg.bas.done t' (by omega) e he
  · rw [val_word _ _ (by omega)]; omega
  · rw [val_upd_apart _ _ (word_length _) (by omega), hg.inp]; congr 1

/-- **The nibble tables**: `buildPart start half` writes the eight tables of `half`, entry `e`
of table `t` being `sel` of the words of registers `start + 4 t + k`, and keeps every byte from
`0x4e0` on outside them. -/
theorem buildPart_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hh : half ≤ 1) (hst : start + 32 ≤ 379) :
    EvmHoare fns ctx rank hidden (Line w F0 [])
      (fun s => ∃ F, Line w F [] s ∧ Base F0 start half F 8) R (P3NativeOrdinary.buildPart start half) := by
  have hb : 0x5000 ≤ base half ∧ base half ≤ 0x6000 := by unfold base; omega
  rw [buildPart_eq]
  have hreg : P3NativeOrdinary.reg start < 2 ^ 256 := by unfold P3NativeOrdinary.reg P3NativeOrdinary.regs; omega
  have e1 := putS_run ctx.calldata F0 0x460 (by decide) _ _ (prun_pushNat ctx.calldata (P3NativeOrdinary.reg start) F0 [])
  let F1 := upd F0 0x460 (word (P3NativeOrdinary.reg start % 2 ^ 256))
  have e2 := putS_run ctx.calldata F1 0x480 (by decide) _ _ (prun_pushNat ctx.calldata (0x5000 + half * 4096) F1 [])
  let F2 := upd F1 0x480 (word ((0x5000 + half * 4096) % 2 ^ 256))
  have out0 : OutAt F0 start half F2 0 := by
    refine ⟨⟨fun k h1 h2 => ?_, fun t' ht' => absurd ht' (by omega), ?_⟩, by decide, ?_⟩
    · show upd F1 _ _ k = _; rw [up_apart _ _ _ _ (by omega)]
      show upd F0 _ _ k = _; rw [up_apart _ _ _ _ (by omega)]
    · show val (upd F1 _ _) _ = _; rw [val_word _ _ (Nat.mod_lt _ (by decide)), Nat.mod_eq_of_lt (by omega)]
      rfl
    · show val (upd F1 _ _) _ = _; rw [val_upd_apart _ _ (word_length _) (by omega)]
      show val (upd F0 _ _) _ = _
      rw [val_word _ _ (Nat.mod_lt _ (by decide)), Nat.mod_eq_of_lt hreg, regAt_eq]; rfl
  have loop : EvmHoare fns ctx rank hidden (fun s => ∃ F t, Line w F [] s ∧ OutAt F0 start half F t)
      (fun s => ∃ F, Line w F [] s ∧ Base F0 start half F 8) R
      (.whileNz (EvmDsl.eLt (ldS 0x480) (EvmDsl.pushNat (0x5000 + (half + 1) * 4096))) outerBody) := by
    refine hoare_while hR hE (Ib := fun s => ∃ F t, Line w F [] s ∧ OutAt F0 start half F t ∧ t < 8)
      (fun s t' ⟨F, t, hs, ha⟩ k e => ⟨F, t, line_stable w F [] s t' hs k e, ha⟩) ?_ ?_
    · refine hoare_ex fun F => hoare_ex fun t => ?_
      intro s ⟨hs, ha⟩
      have := ha.ht
      have tb := ha.bas.tab
      refine cond_branch hR (ltN_run ctx.calldata F 0x480 _ (by decide) (by omega))
        (fun hc t' ht => ⟨F, t, ht, ha, ?_⟩) (fun hc t' ht => ⟨F, ht, ?_⟩) s hs
      · rw [tb] at hc
        exact Classical.byContradiction fun hn => hc (by rw [if_neg (by unfold base; omega)])
      · rw [tb] at hc
        have : t = 8 := Classical.byContradiction fun hn => by
          rw [if_pos (by unfold base; omega)] at hc; exact absurd hc (by decide)
        subst this; exact ha.bas
    · refine hoare_ex fun F => hoare_ex fun t => ?_
      intro s ⟨hs, ha, ht⟩
      exact Tactics.hoare_weaken (fun _ h => h) (fun u ⟨G, hu, hg⟩ => ⟨G, t + 1, hu, hg⟩) (fun _ h => h)
        (outer_body F0 start half hR hE hh hst ha ht) s hs
  exact hoare_seq (prun_sound hR _ e1) (hoare_seq (prun_sound hR _ e2)
    (Tactics.hoare_weaken (fun u hu => ⟨F2, 0, hu, out0⟩) (fun _ h => h) (fun _ h => h) loop))

#assert_std_axioms buildPart_spec

end Loops

end Dreggference.Evm.P3OrdinaryNibble
